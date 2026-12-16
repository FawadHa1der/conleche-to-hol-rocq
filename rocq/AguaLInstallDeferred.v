(** A nonzero pending flag must come from install_value. Track the
    tag, the EREC code, and the actual heap consumed by that call.
    There is no assumption about the source-level form of the row. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLReadOnlyCalls
  AguaLInstallStepGoCode AguaLInstallActions AguaLInstallResultShape
  AguaLErecAllocMeaning AguaLErecInitializedPool AguaLEnvRec AguaLEnvRecReadback AguaLEnvInstallValue
  AguaCheckerSourceProgram AguaCheckerInstallStepGoEntry.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLInstallStepGoCode
  AguaLInstallActions AguaLInstallResultShape AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRec AguaLEnvInstallValue.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallDeferred.

Local Definition pinOnly name := String.eqb name "pin_in".
Local Lemma pin_readonly :
  AguaLReadOnlyCalls.readOnlyProgramb pinOnly AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram invoke exec W U add mul immediate deferred pinned
  X64Words.eqb decVG.

Definition Tagged tag ci code vk :=
  (tag = W 2 /\ ci = W 1 /\ code = W 0 /\ vk = Defn) \/
  (tag = W 3 /\ ci = W 2 /\ code = W 1 /\ vk = Thm) \/
  (tag = W 4 /\ ci = W 0 /\ code = W 2 /\ vk = OpaqueValue).

Lemma kind tag ci code vk :
  Tagged tag ci code vk -> decVK (Z.to_nat (U code)) = Some vk.
Proof.
  intros [(_ & _ & -> & ->)|[(_ & _ & -> & ->)|(_ & _ & -> & ->)]];
    rewrite U_W; reflexivity.
Qed.

Definition Raised sig := X64Words.eqb (hd (W 0) (tl (retVal sig))) (W 0) = false.

Definition Selected k s sig last :=
  exists ci code vk start values called,
    Tagged (locals s 2%nat) ci code vk /\
    PoolSmall (heap start) /\ heap start = heap s /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_value" [locals s 0%nat;locals s 1%nat;ci;code] start = Ok (values,called) /\
    sig = Returned [hd (W 0) values; W 1; hd (W 0) (tl values)] /\
    last = setLocs called [5%nat;7%nat] values.

Local Lemma guard p fuel condition left right s :
  (forall sig t, step p (exec p fuel) left s = Ok (sig,t) -> ReturnedShape sig) ->
  forall yes, evalC condition s = Ok yes ->
  step p (exec p fuel) (Seq (Ite condition left Skip) right) s =
    step p (exec p fuel) (if yes then left else right) s.
Proof.
  intros Shape [] Test; cbn [step]; rewrite Test; cbn [bind]; [|reflexivity].
  destruct (step p (exec p fuel) left s) as [[sig t]|err] eqn:Run; cbn [bind]; [|reflexivity].
  destruct (Shape sig t eq_refl) as (a & b & [-> | ->]); reflexivity.
Qed.

Local Lemma direct p k name s rest sig last :
  step p (exec p k) (Seq (immediate name) rest) s = Ok (sig,last) ->
  Raised sig -> False.
Proof.
  intro Run. cbn [step] in Run.
  destruct (step p (exec p k) (immediate name) s) as [[r t]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (immediate_run _ _ _ _ _ _ Call) as (values & called & _ & Answer & _). subst r.
  cbn [bind] in Run. injection Run as Signal _. subst sig.
  unfold Raised. cbn [retVal tl hd]. rewrite X64Words.eqb_refl. discriminate.
Qed.

Local Lemma selected k s start ci code vk sig last :
  Tagged (locals s 2%nat) ci code vk -> PoolSmall (heap start) ->
  heap start = heap s ->
  locals start 0%nat = locals s 0%nat -> locals start 1%nat = locals s 1%nat ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    (deferred "install_value" ci code) start = Ok (sig,last) ->
  Selected k s sig last.
Proof.
  intros Tag Small Same I V Run.
  destruct (deferred_run _ _ _ _ _ _ _ _ Run)
    as (values & called & Call & Answer & Final).
  rewrite I,V in Call. exists ci,code,vk,start,values,called.
  exact (conj Tag (conj Small (conj Same (conj Call (conj Answer Final))))).
Qed.

Local Transparent pinned.
Local Lemma by_pin k s lo hi ci code vk sig last :
  Tagged (locals s 2%nat) ci code vk -> PoolSmall (heap s) ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    (pinned "pin_in" "check_decl" "install_value" lo hi ci code) s = Ok (sig,last) ->
  Raised sig -> Selected k s sig last.
Proof.
  intros Tag Small Run Flag.
  unfold pinned in Run. cbn [step evalArgs evalE bind] in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "pin_in" [locals s 3%nat;lo;hi] s) as [[ps t]|err] eqn:Pin;
    cbn [bind] in Run; [|discriminate].
  cbn [step evalC evalCmp evalE setLocs setLoc locals hd tl Nat.eqb bind] in Run.
  destruct (X64Words.eqb (hd (W 0) ps) (W 0)); cbn [negb bind step] in Run.
  - apply (selected k s (setLocs t [4%nat] ps) ci code vk sig last Tag).
    + exact (call_pool _ _ _ _ _ _ _ Pin Small).
    + pose proof (AguaLReadOnlyCalls.read_only_call pinOnly AguaCheckerSourceProgram
        k "pin_in" _ _ _ _ (AguaLReadOnlyCalls.read_only_program_closed
          _ _ pin_readonly) eq_refl Pin) as Same.
      rewrite Same. reflexivity.
    + exact (f_equal (fun l : nat -> word => l 0%nat) (@invoke_locals _ _ _ _ _ _ _ Pin)).
    + exact (f_equal (fun l : nat -> word => l 1%nat) (@invoke_locals _ _ _ _ _ _ _ Pin)).
    + exact Run.
  - exfalso. exact (direct AguaCheckerSourceProgram k "check_decl" (setLocs t [4%nat] ps)
      (deferred "install_value" ci code) sig last Run Flag).
Qed.
Local Opaque pinned.

Theorem dispatch_selected k s sig last :
  PoolSmall (heap s) ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    (dispatch "pin_in" "check_decl" "install_value") s = Ok (sig,last) ->
  Raised sig -> Selected k s sig last.
Proof.
  intros Small Run Flag. unfold dispatch in Run.
  erewrite guard with (yes:=X64Words.eqb (locals s 2%nat) (W 2)) in Run;
    [|intros; eapply pinned_shape; eassumption|reflexivity].
  destruct (X64Words.eqb (locals s 2%nat) (W 2)) eqn:Two.
  - apply X64Words.eqb_spec in Two.
    refine (by_pin k s _ _ _ _ Defn _ _ _ Small Run Flag).
    left. exact (conj Two (conj eq_refl (conj eq_refl eq_refl))).
  - erewrite guard with (yes:=X64Words.eqb (locals s 2%nat) (W 3)) in Run;
      [|intros; eapply deferred_shape; eassumption|reflexivity].
    destruct (X64Words.eqb (locals s 2%nat) (W 3)) eqn:Three.
    + apply X64Words.eqb_spec in Three.
      refine (selected k s s _ _ Thm _ _ _ Small eq_refl eq_refl eq_refl Run).
      right. left. exact (conj Three (conj eq_refl (conj eq_refl eq_refl))).
    + erewrite guard with (yes:=X64Words.eqb (locals s 2%nat) (W 4)) in Run;
        [|intros; eapply pinned_shape; eassumption|reflexivity].
      destruct (X64Words.eqb (locals s 2%nat) (W 4)) eqn:Four.
      * apply X64Words.eqb_spec in Four.
        refine (by_pin k s _ _ _ _ OpaqueValue _ _ _ Small Run Flag).
        right. right. exact (conj Four (conj eq_refl (conj eq_refl eq_refl))).
      * destruct (immediate_run _ _ _ _ _ _ Run) as (values & called & _ & Answer & _). subst sig.
        unfold Raised in Flag. cbn [retVal hd tl] in Flag.
        rewrite X64Words.eqb_refl in Flag. discriminate.
Qed.

Definition Installed fuel index view s values final :=
  exists k rv reset tag raw ci code vk start next group called,
    fuel = Datatypes.S k /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "iw_reset" [] (State (heap s) (localsInit [index;view])) = Ok (rv,reset) /\
    ld64 (heap reset) (tier0 67) (add (W 1) (mul (W 8) index)) = Ok tag /\
    ld64 (heap reset) (tier0 67) (add (W 2) (mul (W 8) index)) = Ok raw /\
    Tagged tag ci code vk /\ PoolSmall (heap start) /\ heap start = heap reset /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_value" [index;view;ci;code] start = Ok ([next;group],called) /\
    values = [next;W 1;group] /\ heap final = heap called /\
    decVG (AguaLEnvRecReadback.active (heap final)) (Z.to_nat (U group)) =
      Some (installedGroup (heap start) index vk).

Theorem installed fuel index view s values final :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_step_go" [index;view] s = Ok (values,final) ->
  X64Words.eqb (hd (W 0) (tl values)) (W 0) = false ->
  Installed fuel index view s values final.
Proof.
  intros Small Go Flag.
  destruct (checker_install_step_go_entry _ _ _ _ _ _ Go)
    as (k & rv & reset & tag & raw & sig & last & Fuel & Reset & Tag & Name & Run & Result & Final).
  set (entry := setLoc (setLoc (setLocs reset [6%nat] rv) 2 tag) 3
    (evalBin BAnd raw (W 4294967295))) in *.
  assert (Size : PoolSmall (heap entry)) by exact (call_pool _ _ _ _ _ _ _ Reset Small).
  pose proof (@invoke_locals _ _ _ _ _ _ _ Reset) as Locals.
  assert (I : locals entry 0%nat = index).
  { unfold entry. cbn [setLoc setLocs locals hd tl Nat.eqb]. rewrite Locals. reflexivity. }
  assert (V : locals entry 1%nat = view).
  { unfold entry. cbn [setLoc setLocs locals hd tl Nat.eqb]. rewrite Locals. reflexivity. }
  rewrite Result in Flag.
  destruct (dispatch_selected k entry sig last Size Run Flag)
    as (ci & code & vk & start & returned & called & Kind & Fits & Same & Call & Answer & Exit).
  change (Tagged tag ci code vk) in Kind.
  rewrite I,V in Call.
  destruct (install _ _ _ _ _ _ _ _ _ Fits (kind _ _ _ _ Kind) Call)
    as (next & group & Returned & _ & Decode).
  subst returned. exists k,rv,reset,tag,raw,ci,code,vk,start,next,group,called.
  split; [exact Fuel|]. split; [exact Reset|]. split; [exact Tag|]. split; [exact Name|].
  split; [exact Kind|]. split; [exact Fits|]. split; [exact Same|]. split; [exact Call|].
  split; [rewrite Result, Answer; reflexivity|].
  rewrite Final, Exit. exact (conj eq_refl Decode).
Qed.

End AguaLInstallDeferred.
Print Assumptions AguaLInstallDeferred.installed.
