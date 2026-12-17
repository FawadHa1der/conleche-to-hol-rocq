(** Each parser's tiered write receives the successful level_get
    result before the scan can continue. It is narrow even when
    a later statement of the surrounding loop aborts. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLFrontUniversePutCode AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingSliceNumbers AguaLPendingSliceCopies
  AguaLPendingPinReadLevel AguaLPendingTempHandles AguaLPendingTempListAfterLevelGet
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLFrontUniversePutCode AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingSliceNumbers AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterListStores.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U exec invoke.
Definition parser owner := owner = "ls_put" \/ owner = "pre_ls_put".
Section Root.
Variables input pins : list X64Words.byte.
Variable fuel : nat.
Local Notation At := (site fuel (loaded input pins)).
Fixpoint Scope owner (k:nat) c s {struct c} : Prop := match c with
  | Seq a b => Scope owner k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      At owner (Datatypes.S k) a s -> Scope owner k b t
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => forall j u, Scope owner j a u
  | St64T _ _ _ e => forall v, evalE e s = Ok v -> Low v
  | _ => True
  end.
Lemma append owner k s : Low (locals s 7) -> Scope owner k universePutAppend s.
Proof.
  intro Small. unfold universePutAppend.
  split;[split;exact I|]. intros t Check _.
  destruct (AguaLPendingSliceCopies.eligible _ _ _ _ Check) as [End _]. subst t.
  split;[|intros;split;[exact I|intros;exact I]].
  intros v Eval. change (Ok (locals s 7) = Ok v) in Eval.
  injection Eval as Same. subst v. exact Small.
Qed.
Lemma number owner k num read s : Scope owner k (universePutNumber num read "level_get") s.
Proof.
  unfold universePutNumber.
  split;[exact I|]. intros a _ _.
  split;[split;[split;[exact I|intros;exact I]|exact I]|]. intros b _ _.
  split;[exact I|]. intros c _ _.
  split;[split;exact I|]. intros d _ _.
  split;[exact I|]. intros e Run Path.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & replies & mid & _ & Call & End).
  subst e. apply append.
  exact (AguaLPendingTempListAfterLevelGet.loaded_read _ _ _ _ _ _ _ _ _ _ _ Path Call).
Qed.
Lemma iteration owner k limit b num read s : Scope owner k (scan limit b num read) s.
Proof.
  unfold scan.
  split;[split;[split;[exact I|intros;exact I]|exact I]|]. intros a _ _.
  split;[exact I|]. intros c _ _.
  split;[split;[split;[exact I|intros;exact I]|exact I]|]. intros d _ _.
  split;[apply number|exact I].
Qed.
Lemma list_body owner k limit b num read s : Scope owner k (levels limit b num read) s.
Proof.
  unfold levels.
  do 3 (split;[exact I|];intros ? _ _).
  split;[split;exact I|]. intros d _ _.
  split;[exact I|]. intros e _ _.
  split;[intros;apply iteration|intros;exact I].
Qed.
Lemma reached owner n c s : At owner n c s -> parser owner ->
  match n with O => True | Datatypes.S k => Scope owner k c s end.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup]; intro Which.
  - destruct Which as [Bad|Bad];discriminate Bad.
  - exact (proj1 (IH Which)).
  - exact (proj2 (IH Which) mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 (IH Which))|exact (proj2 (IH Which))].
  - exact (IH Which k s).
  - destruct k;[exact I|exact (IH Which)].
  - destruct k;[exact I|]. destruct Which as [Live|Rom].
    + subst f. rewrite live_list in Lookup. injection Lookup as Eq. subst fd. apply list_body.
    + subst f. rewrite rom_list in Lookup. injection Lookup as Eq. subst fd. apply list_body.
Qed.
Theorem store owner k a tier j e s v :
  parser owner -> At owner (Datatypes.S k) (St64T a tier j e) s ->
  evalE e s = Ok v -> Low v.
Proof. intros Which Path. exact (reached _ _ _ _ Path Which v). Qed.
End Root.
End AguaLPendingTempListAfterListStores.
Print Assumptions AguaLPendingTempListAfterListStores.list_body
  AguaLPendingTempListAfterListStores.store.
