(** For normal paths to cursor publication, a previous early exit
    cannot have been taken. This lets the same syntactic test cover
    list parsers that return directly from the loop as well as parsers
    that publish after the loop. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBce AguaLBceFacts
  AguaLBcePostContract AguaLBcePost AguaLArenaPool AguaLProtectedControlCell
  AguaLPendingMissScope AguaLPendingSliceSingle AguaLPendingSliceCopies AguaLPendingSliceCount
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceFacts
  AguaLBcePostContract AguaLBcePost AguaLArenaPool AguaLProtectedControlCell
  AguaLPendingSliceCopies AguaLPendingSliceCount.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterFrontierCode.
Local Notation P := AguaCheckerSourceProgram.
Local Notation exits := AguaLPendingMissScope.exits.
Local Notation clean := AguaLPendingSliceSingle.clean.
Definition Saved j s := locals s j = poolTop (heap s).
Definition untouched j c := unwritten j c && controlSafeb (W 0) helpers c.
Fixpoint stays j c := match c with
  | Seq a b => exits b || (stays j a && stays j b)
  | Ite _ a b => stays j a && stays j b
  | While _ a => negb (AguaLBce.hasBrk a) && stays j a
  | _ => untouched j c
  end.
Definition writes j e := match e with
  | Binary BAdd (Var x) _ => Nat.eqb j x
  | _ => false
  end.
Fixpoint verified j c := match c with
  | Seq a b => verified j a && verified j b && (clean b || stays j a)
  | Ite _ a b => verified j a && verified j b
  | While _ a => verified j a && stays j a
  | St64 _ _ e => writes j e
  | _ => true
  end.
Local Opaque AguaCheckerSourceProgram W U exec invoke.
Lemma unchanged j c : untouched j c = true -> Keeps (Saved j) c.
Proof.
  unfold untouched. intro Clear. apply andb_true_iff in Clear as [Safe Top].
  intros k s t Before Run.
  pose proof (@fsound_stepExec P k c s AguaLBce.empty Normal t Run (holds_empty s)) as Post.
  assert (Same : poolTop (heap t) = poolTop (heap s)).
  { exact (exec_control_preserved _ _ _ _ AguaLPendingSliceCount.closed
      c s Normal t Top (eq_trans (exec_unroll P k c s) Run)). }
  unfold Saved. rewrite Same,(post_locals Post _ (AguaLPendingSliceCopies.outside _ _ Safe)).
  exact Before.
Qed.
Lemma keeps j c : stays j c = true -> Keeps (Saved j) c.
Proof.
  induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intro Good;cbn [stays] in Good;try exact (unchanged _ _ Good).
  - apply orb_true_iff in Good as [Exit|Both].
    + intros k s t _ Run. destruct (seq_normal _ _ _ _ _ Run) as (u & _ & Tail).
      exact (False_rect _ (AguaLPendingMissScope.no_normal _ _ _ _ Exit Tail)).
    + apply andb_true_iff in Both as [A B]. exact (sequence _ _ _ (IHa A) (IHb B)).
  - apply andb_true_iff in Good as [A B]. exact (branch _ _ _ _ (IHa A) (IHb B)).
  - apply andb_true_iff in Good as [Breaks A]. apply negb_true_iff in Breaks.
    exact (loop _ _ _ Breaks (IH A)).
Qed.
Fixpoint Scope k c s {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t,
      step P (exec P (Nat.pred k)) a s = Ok (Normal,t) -> Scope k b t
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => clean a = true \/ exists j,
      verified j a = true /\ stays j a = true /\ Saved j s
  | St64 _ _ e => forall b d x, e = Binary BAdd b d ->
      evalE b s = Ok x -> x = poolTop (heap s)
  | _ => True
  end.
Lemma silent k c s : clean c = true -> Scope k c s.
Proof.
  revert s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s Good;cbn [AguaLPendingSliceSingle.clean] in Good;cbn [Scope];
    try exact I;try discriminate Good.
  - apply andb_true_iff in Good as [A B]. split;[exact (IHa s A)|intros;apply IHb;exact B].
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa s A) (IHb s B)).
  - left. exact Good.
Qed.
Lemma scoped k j c s : verified j c = true -> Saved j s -> Scope k c s.
Proof.
  revert s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s Good Start;cbn [verified] in Good;cbn [Scope];try exact I.
  - intros b d x Eq Eval. subst e. destruct b;try discriminate Good.
    cbn [writes] in Good. apply Nat.eqb_eq in Good. subst j.
    cbn [evalE] in Eval. injection Eval as Same. subst x. exact Start.
  - apply andb_true_iff in Good as [Pair Flow]. apply andb_true_iff in Pair as [A B].
    split;[exact (IHa s A Start)|]. intros t Run. apply orb_true_iff in Flow as [Done|Keep].
    + exact (silent _ _ _ Done).
    + exact (IHb t B (keeps _ _ Keep _ _ _ Start Run)).
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa s A Start) (IHb s B Start)).
  - apply andb_true_iff in Good as [A Keep]. right. exists j. exact (conj A (conj Keep Start)).
Qed.
End AguaLPendingTempListAfterFrontierCode.
Print Assumptions AguaLPendingTempListAfterFrontierCode.keeps
  AguaLPendingTempListAfterFrontierCode.scoped.
