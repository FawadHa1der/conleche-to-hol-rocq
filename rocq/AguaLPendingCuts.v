(** Isolate the two families of calls which still need a proof about
    old EREC entries. This is a decomposition, without hypotheses on
    what either family returns or how it affects EREC. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLReadOnlyCalls
  AguaLInstallStepGoCode AguaLInstallActions AguaLInstallResultShape AguaLInstallDeferred
  AguaLErecAllocMeaning AguaLErecInitializedPool AguaLEnvRec AguaLPendingDecode
  AguaLPendingPool AguaLPendingArms AguaCheckerSourceProgram
  AguaCheckerInstallDeclGuard AguaCheckerInstallStepGoEntry.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLInstallStepGoCode
  AguaLInstallActions AguaLInstallResultShape AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRec AguaLPendingDecode AguaLPendingArms.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingCuts.
Local Opaque AguaCheckerSourceProgram invoke exec W U add mul immediate deferred pinned
  X64Words.eqb decVG.

Definition Zero sig := X64Words.eqb (hd (W 0) (tl (retVal sig))) (W 0) = true.
Definition Checked k s sig last :=
  exists start values called,
    heap start = heap s /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_decl" [locals s 0%nat;locals s 1%nat] start = Ok (values,called) /\
    sig = Returned [hd (W 0) values;W 0;W 0] /\ last = setLocs called [5%nat] values.

Local Lemma not_deferred k ci code s sig last :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    (deferred "install_value" ci code) s = Ok (sig,last) -> Zero sig -> False.
Proof.
  intros Run Flag.
  destruct (deferred_run _ _ _ _ _ _ _ _ Run) as (results & called & _ & Answer & _).
  rewrite Answer in Flag. unfold Zero in Flag. cbn [hd tl retVal] in Flag.
  apply X64Words.eqb_spec in Flag. apply (f_equal U) in Flag.
  rewrite !U_W in Flag. discriminate.
Qed.

Local Lemma called_direct k s ci code sig last :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    (Seq (immediate "check_decl") (deferred "install_value" ci code)) s = Ok (sig,last) ->
  exists values called,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_decl" [locals s 0%nat;locals s 1%nat] s = Ok (values,called) /\
    sig = Returned [hd (W 0) values;W 0;W 0] /\ last = setLocs called [5%nat] values.
Proof.
  intro Run. cbn [step] in Run.
  destruct (step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    (immediate "check_decl") s) as [[r t]|err] eqn:Direct;
    cbn [bind] in Run; [|discriminate].
  destruct (immediate_run _ _ _ _ _ _ Direct) as (values & called & Call & Answer & Exit).
  subst r t. cbn [bind] in Run. injection Run as Signal Final. subst sig last.
  exists values,called. exact (conj Call (conj eq_refl eq_refl)).
Qed.

Local Transparent pinned.
Local Lemma pinned_check k s lo hi ci code sig last :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    (pinned "pin_in" "check_decl" "install_value" lo hi ci code) s = Ok (sig,last) ->
  Zero sig -> Checked k s sig last.
Proof.
  intros Run Flag. unfold pinned in Run. cbn [step evalArgs evalE bind] in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "pin_in" [locals s 3%nat;lo;hi] s) as [[ps t]|err] eqn:Pin;
    cbn [bind] in Run; [|discriminate].
  pose proof (AguaLReadOnlyCalls.read_only_call AguaLInstallDeferred.pinOnly
    AguaCheckerSourceProgram k "pin_in" _ _ _ _ (AguaLReadOnlyCalls.read_only_program_closed
      _ _ AguaLInstallDeferred.pin_readonly) eq_refl Pin) as Same. subst t.
  cbn [step evalC evalCmp evalE setLocs setLoc locals hd tl Nat.eqb bind] in Run.
  destruct (X64Words.eqb (hd (W 0) ps) (W 0)); cbn [negb bind step] in Run.
  - exfalso. exact (not_deferred _ _ _ _ _ _ Run Flag).
  - destruct (called_direct k (setLocs s [4%nat] ps) ci code sig last Run)
      as (values & called & Call & Answer & Exit).
    exists (setLocs s [4%nat] ps),values,called.
    exact (conj eq_refl (conj Call (conj Answer Exit))).
Qed.
Local Opaque pinned.

Lemma checked_dispatch k s sig last :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    (dispatch "pin_in" "check_decl" "install_value") s = Ok (sig,last) ->
  Zero sig -> Checked k s sig last.
Proof.
  intros Run Flag. unfold dispatch in Run.
  erewrite AguaLInstallDeferred.guard with (yes:=X64Words.eqb (locals s 2%nat) (W 2)) in Run;
    [|intros; eapply pinned_shape; eassumption|reflexivity].
  destruct (X64Words.eqb (locals s 2%nat) (W 2)).
  - exact (pinned_check _ _ _ _ _ _ _ _ Run Flag).
  - erewrite AguaLInstallDeferred.guard with (yes:=X64Words.eqb (locals s 2%nat) (W 3)) in Run;
      [|intros; eapply deferred_shape; eassumption|reflexivity].
    destruct (X64Words.eqb (locals s 2%nat) (W 3)).
    + exfalso. exact (not_deferred _ _ _ _ _ _ Run Flag).
    + erewrite AguaLInstallDeferred.guard with (yes:=X64Words.eqb (locals s 2%nat) (W 4)) in Run;
        [|intros; eapply pinned_shape; eassumption|reflexivity].
      destruct (X64Words.eqb (locals s 2%nat) (W 4)).
      * exact (pinned_check _ _ _ _ _ _ _ _ Run Flag).
      * destruct (immediate_run _ _ _ _ _ _ Run) as (values & called & Call & Answer & Exit).
        exists s,values,called. exact (conj eq_refl (conj Call (conj Answer Exit))).
Qed.

Theorem immediate_check fuel i v s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_step_go" [i;v] s = Ok (values,t) ->
  X64Words.eqb (hd (W 0) (tl values)) (W 0) = true ->
  exists k start results called,
    fuel = Datatypes.S k /\ erecP (heap start) = erecP (heap s) /\
    (PoolSmall (heap s) -> PoolSmall (heap start)) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_decl" [i;v] start = Ok (results,called) /\
    values = [hd (W 0) results;W 0;W 0] /\ heap t = heap called.
Proof.
  intros Go Flag.
  destruct (checker_install_step_go_entry _ _ _ _ _ _ Go)
    as (k & rv & reset & tag & raw & sig & last & Fuel & Reset & _ & _ & Run & Result & Final).
  set (entry := setLoc (setLoc (setLocs reset [6%nat] rv) 2 tag) 3
    (evalBin BAnd raw (W 4294967295))) in *.
  pose proof (@invoke_locals _ _ _ _ _ _ _ Reset) as Locals.
  assert (I : locals entry 0%nat = i).
  { unfold entry. cbn [setLoc setLocs locals hd tl Nat.eqb]. rewrite Locals. reflexivity. }
  assert (V : locals entry 1%nat = v).
  { unfold entry. cbn [setLoc setLocs locals hd tl Nat.eqb]. rewrite Locals. reflexivity. }
  rewrite Result in Flag.
  destruct (checked_dispatch _ _ _ _ Run Flag) as (start & results & called & Same & Call & Answer & Exit).
  rewrite I,V in Call. exists k,start,results,called. split; [exact Fuel|].
  split; [rewrite Same; exact (AguaLPendingPool.pool _ _ _ _ _ _ reset_allowed Reset)|].
  split; [intro Size; rewrite Same; exact (call_pool _ _ _ _ _ _ _ Reset Size)|].
  split; [exact Call|]. split; [rewrite Result, Answer; reflexivity|].
  rewrite Final, Exit. reflexivity.
Qed.

(** [and_pin_ok] is always run. When the pending flag is raised all
    remaining calls extend EREC. Otherwise the only intervening call
    for which an extension is still needed is [check_decl]. *)
Theorem declaration_cuts fuel i v s values t :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_decl_step" [i;v] s = Ok (values,t) ->
  exists k guard checked middle ready returned done depth dispatch results action,
    fuel = Datatypes.S k /\ heap guard = heap s /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "and_pin_ok" [i] guard = Ok (checked,middle) /\
    hd (W 0) checked <> W 0 /\ heap ready = heap middle /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_step" [i;v] ready = Ok (returned,done) /\
    values = [hd (W 0) returned] /\ heap t = heap done /\
    k = Datatypes.S depth /\ erecP (heap dispatch) = erecP (heap middle) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram depth)
      "install_step_go" [i;v] dispatch = Ok (results,action) /\
    ((X64Words.eqb (hd (W 0) (tl results)) (W 0) = false /\
      ArrExt (erecP (heap middle)) (erecP (heap t))) \/
     (exists budget start replies called,
        depth = Datatypes.S budget /\ erecP (heap start) = erecP (heap middle) /\
        PoolSmall (heap start) /\
        invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram budget)
          "check_decl" [i;v] start = Ok (replies,called) /\
        results = [hd (W 0) replies;W 0;W 0] /\ heap action = heap called /\
        ArrExt (erecP (heap called)) (erecP (heap t)))).
Proof.
  intros Small Call.
  destruct (checker_install_decl_guard _ _ _ _ _ _ Call)
    as (k & guard & checked & middle & ready & returned & done &
        Fuel & Start & Guard & Passed & Mid & Install & Values & Final & _).
  assert (Size : PoolSmall (heap ready)).
  { rewrite Mid. rewrite <- Start in Small. exact (call_pool _ _ _ _ _ _ _ Guard Small). }
  destruct (through_step _ _ _ _ _ _ Size Install)
    as (depth & dispatch & results & action & Level & Bound & Prefix & Go & _ & After & Deferred).
  rewrite Mid in Prefix, Deferred.
  exists k,guard,checked,middle,ready,returned,done,depth,dispatch,results,action.
  split; [exact Fuel|]. split; [exact Start|]. split; [exact Guard|]. split; [exact Passed|].
  split; [exact Mid|]. split; [exact Install|]. split; [exact Values|]. split; [exact Final|].
  split; [exact Level|]. split; [exact Prefix|]. split; [exact Go|].
  rewrite Final.
  destruct (X64Words.eqb (hd (W 0) (tl results)) (W 0)) eqn:Flag.
  - right. destruct (immediate_check _ _ _ _ _ _ Go Flag)
      as (budget & start & replies & called & Level' & Frame & Valid & Check & Return & Output).
    exists budget,start,replies,called.
    split; [exact Level'|]. split; [exact (eq_trans Frame Prefix)|].
    split; [exact (Valid Bound)|]. split; [exact Check|]. split; [exact Return|].
    split; [exact Output|]. rewrite <- Output. exact After.
  - left. split; [reflexivity|]. apply Deferred. first [exact Flag|reflexivity].
Qed.

End AguaLPendingCuts.
Print Assumptions
  AguaLPendingCuts.immediate_check
  AguaLPendingCuts.declaration_cuts.
