(** A failed old-slot frame on an observed suffix can be traced to
    a concrete and_pin_ok or check_decl subcall losing that group.
    Comparison of decoded groups is decidable constructively. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLEnvRec
  AguaLErecAllocMeaning AguaLInstallFoldOrdered AguaCheckerSourceProgram
  AguaLPendingDecode AguaLPendingOriginStep AguaLPendingInstalledFold
  AguaLPendingCuts AguaLPendingSuffix.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLEnvRec
  AguaLErecAllocMeaning AguaLInstallFoldOrdered AguaLPendingDecode
  AguaLPendingOriginStep AguaLPendingInstalledFold AguaLPendingCuts AguaLPendingSuffix.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLoss.
Local Opaque AguaCheckerSourceProgram invoke exec W U decVG.

Local Lemma handles k (x y : handle k) : {x = y} + {x <> y}.
Proof.
  destruct (Z.eq_dec (value x) (value y)) as [Same|Different].
  - left. apply value_injective, Same.
  - right. intro Eq. subst y. apply Different. reflexivity.
Qed.
Local Lemma headers (x y : IConstantVal) : {x = y} + {x <> y}.
Proof. decide equality; first [apply handles|apply list_eq_dec, handles]. Qed.
Local Lemma groups (x y : ValueGroup) : {x = y} + {x <> y}.
Proof. decide equality; first [apply handles|apply headers|decide equality]. Qed.

Definition Reads m g group :=
  decVG (erecP m) (Z.to_nat (U g)) = Some group.

Local Lemma reads_dec m g group : Reads m g group \/ ~ Reads m g group.
Proof.
  unfold Reads. destruct (decVG (erecP m) (Z.to_nat (U g))) as [x|].
  - destruct (groups x group) as [->|Ne].
    + left. reflexivity.
    + right. intro Eq. injection Eq as Same. exact (Ne Same).
  - right. discriminate.
Qed.

Lemma suffix_size lo hi a m result final :
  Ordered AguaCheckerSourceProgram "install_decl_step" lo hi a m result final ->
  PoolSmall final -> PoolSmall m.
Proof.
  intro Order. induction Order as [n x first|
    n len x first fuel s values t r last Lt Begin Run Tail IH].
  - exact (fun H => H).
  - intro Small. rewrite <- Begin. exact (prior _ _ _ _ _ _ Run (IH Small)).
Qed.

Definition LostIn fuel i v s t g group :=
  exists k guard checked middle ready returned done,
    fuel = Datatypes.S k /\ heap guard = heap s /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "and_pin_ok" [i] guard = Ok (checked,middle) /\
    hd (W 0) checked <> W 0 /\ heap ready = heap middle /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_step" [i;v] ready = Ok (returned,done) /\ heap t = heap done /\
    ((Reads (heap guard) g group /\ ~ Reads (heap middle) g group) \/
     (exists depth dispatch results action budget start replies called,
        k = Datatypes.S depth /\ erecP (heap dispatch) = erecP (heap middle) /\
        invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram depth)
          "install_step_go" [i;v] dispatch = Ok (results,action) /\
        depth = Datatypes.S budget /\ erecP (heap start) = erecP (heap middle) /\
        PoolSmall (heap start) /\
        invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram budget)
          "check_decl" [i;v] start = Ok (replies,called) /\
        results = [hd (W 0) replies;W 0;W 0] /\ heap action = heap called /\
        ArrExt (erecP (heap called)) (erecP (heap t)) /\
        Reads (heap start) g group /\ ~ Reads (heap called) g group)).

Theorem lost fuel i v s values t g group :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_decl_step" [i;v] s = Ok (values,t) ->
  Reads (heap s) g group ->
  ~ Reads (heap t) g group ->
  LostIn fuel i v s t g group.
Proof.
  intros Size Run Entry Missing.
  destruct (declaration_cuts _ _ _ _ _ _ Size Run) as
    (k & guard & checked & middle & ready & returned & done & depth & dispatch & results & action &
     Fuel & Start & Guard & Passed & Mid & Step & Values & Last & Level & Frame & Go & Branch).
  exists k,guard,checked,middle,ready,returned,done. split; [exact Fuel|]. split; [exact Start|].
  split; [exact Guard|]. split; [exact Passed|].
  split; [exact Mid|]. split; [exact Step|]. split; [exact Last|].
  destruct (reads_dec (heap middle) g group) as [Kept|Gone].
  - right. destruct Branch as [[_ Grow]|(budget & start & replies & called &
      Depth & Same & Small & Check & Result & Output & More)].
    + exfalso. exact (Missing (decVG_ext _ _ _ _ Grow Kept)).
    + exists depth,dispatch,results,action,budget,start,replies,called.
      split; [exact Level|]. split; [exact Frame|]. split; [exact Go|].
      split; [exact Depth|]. split; [exact Same|]. split; [exact Small|].
      split; [exact Check|]. split; [exact Result|]. split; [exact Output|].
      split; [exact More|]. split; [unfold Reads; rewrite Same; exact Kept|].
      intro Here. exact (Missing (decVG_ext _ _ _ _ More Here)).
  - left. split; [rewrite Start; exact Entry|exact Gone].
Qed.

Theorem keeps lo hi acc m result final j g index v group :
  PoolSmall final ->
  (forall n a fuel s values t,
    lo <= n < hi ->
    steps lo n acc m a (heap s) ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "install_decl_step" [W (Z.of_nat n);a] s = Ok (values,t) ->
    steps (Datatypes.S n) hi (hd (W 0) values) (heap t) result final ->
    j < pendCount (heap s) -> Stored (heap s) j g index v ->
    ~ LostIn fuel (W (Z.of_nat n)) a s t g group) ->
  Keeps lo hi acc m result final j g index v group.
Proof.
  intros Size Safe n a fuel s values t Range Before Call After At Entry Decode.
  destruct (reads_dec (heap t) g group) as [Found|Missing]; [exact Found|].
  exfalso. apply (Safe n a fuel s values t Range Before Call After At Entry).
  pose proof (suffix_size _ _ _ _ _ _ After Size) as Small.
  exact (lost _ _ _ _ _ _ _ _ (prior _ _ _ _ _ _ Call Small) Call Decode Missing).
Qed.
End AguaLPendingLoss.
Print Assumptions
  AguaLPendingLoss.lost
  AguaLPendingLoss.keeps.
