(** The second division buffer starts at the checked end of the first. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaPool
  AguaLArenaPoolAddress AguaLFrontPoolRoom AguaLPendingPoolDiv AguaLPendingPoolDivLoops
  AguaLPendingSliceCopies AguaLPendingSliceDirect AguaLPendingSliceSingle AguaLPendingSliceBounds
  AguaLPendingSliceGuards AguaLPendingSliceDiv AguaLPendingLqPath AguaLPendingSliceTrace
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaPool
  AguaLArenaPoolAddress AguaLFrontPoolRoom AguaLPendingPoolDiv AguaLPendingPoolDivLoops
  AguaLPendingSliceBounds AguaLPendingSliceSingle AguaLPendingSliceGuards AguaLPendingSliceDiv
  AguaLPendingLqPath AguaLPendingSliceTrace.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiDiv.
Local Notation P := AguaCheckerSourceProgram.
Definition Write c s :=
  forall b d x y,
    c = St64 1 (Const (W 0)) (Binary BAdd b d) ->
    evalE b s = Ok x -> evalE d s = Ok y ->
    Capacity (heap s) -> U (poolTop (heap s)) <= U x.
Fixpoint Safe k c s {struct c} : Prop :=
  match c with
  | Seq a b => Safe k a s /\ forall mid,
      step P (exec P (Nat.pred k)) a s = Ok (Normal,mid) -> Safe k b mid
  | Ite _ a b => Safe k a s /\ Safe k b s
  | While _ a => clean a = true
  | St64 _ _ _ => Write c s
  | _ => True
  end.
Lemma silent k c s : clean c = true -> Safe k c s.
Proof.
  revert s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s Good; cbn [clean] in Good; cbn [Safe]; try exact I; try discriminate Good.
  - apply andb_true_iff in Good as [A B]. split; [exact (IHa s A)|].
    intros t _. exact (IHb t B).
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa s A) (IHb s B)).
  - exact Good.
Qed.
Lemma ordinary k xs c s : protected xs c = true -> Safe k c s.
Proof.
  unfold protected. intros H. apply andb_true_iff in H as [H _].
  apply andb_true_iff in H as [H _]. exact (silent k c s H).
Qed.
Lemma group k a b c s :
  Safe k (Seq (Seq a b) c) s -> Safe k (Seq a (Seq b c)) s.
Proof.
  intros [[A B] C]. split;[exact A|]. intros t Left. split;[exact (B t Left)|].
  intros u Right. apply C. cbn [step]. rewrite Left. exact Right.
Qed.
Lemma after k c t s :
  clean c = true ->
  (forall u, step P (exec P (Nat.pred k)) c s = Ok (Normal,u) -> Safe k t u) ->
  Safe k (Seq c t) s.
Proof. intros Clean Next. exact (conj (silent k c s Clean) Next). Qed.
Lemma after_guard k cond c s :
  (evalC cond s = Ok false -> Safe k c s) ->
  Safe k (Seq (Ite cond (Stop (Const (W 0))) Skip) c) s.
Proof.
  intro Next. apply after; [reflexivity|]. intros t Run.
  destruct (AguaLPendingSliceCopies.eligible _ _ _ _ Run) as [Eq Test]. subst t. exact (Next Test).
Qed.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke X64Words.eqb.
Lemma divided k s n : locals s 6 = add (poolTop (heap s)) n ->
  U n <= U (free (heap s)) -> U (locals s 5) <= U (sub (free (heap s)) n) ->
  Safe k divide s.
Proof.
  intros Base First Second. unfold divide,finish. do 5 apply group.
  split; [exact (ordinary k regs work s frame)|]. intros t Run.
  destruct (transfer _ _ _ _ _ frame Run) as [Loc [Top Free]].
  split; [|intros;exact I]. intros b d x y Cmd A B Cap.
  injection Cmd as L R. subst b d. cbn [evalE] in A,B.
  injection A as X. injection B as Y. subst x y.
  rewrite (Loc 6%nat (or_intror (or_introl eq_refl))),Base,<- Top.
  rewrite <- Free in First.
  rewrite (pool_slice_add_unsigned _ _
    (pool_room_small _ _ _ (proj1 Cap) (fits _ _ Cap First))).
  pose proof (U_range n). lia.
Qed.
Local Ltac assign :=
  let t := fresh "mid" in let H := fresh "Set" in let Eq := fresh "Eq" in
  split;[exact I|];intros t H;cbn [step evalE bind] in H;injection H as Eq;subst t.
Lemma divmod fd k s :
  lookup P "nat_divmod" = Some fd -> Safe k (body fd) s.
Proof.
  intro Find. rewrite code in Find. injection Find as Decl. subst fd. rewrite layout.
  unfold reserve. split;[exact I|]. intros t Read.
  rewrite (AguaLPendingSliceDirect.loaded _ 4 _ _ Read). assign. assign.
  apply after;[reflexivity|]. intros u Branch.
  rewrite (AguaLPendingSliceSingle.stopped_branch _ _ _ _ _ _ _ _ Branch).
  assign. apply after_guard. intro Guard1. apply after_guard. intro Guard2.
  cbn [evalC evalE evalCmp bind] in Guard1,Guard2.
  injection Guard1 as First. injection Guard2 as Second.
  apply Z.ltb_ge in First. apply Z.ltb_ge in Second. assign.
  apply (divided _ _ (locals s 1));[reflexivity|exact First|exact Second].
Qed.
Lemma reached fuel initial owner k c s :
  site fuel initial owner k c s -> owner = "nat_divmod" -> Safe k c s.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup]; intro Pick.
  - discriminate Pick.
  - exact (proj1 (IH Pick)).
  - exact (proj2 (IH Pick) mid Prefix).
  - destruct b; [exact (proj1 (IH Pick))|exact (proj2 (IH Pick))].
  - exact (silent _ _ _ (IH Pick)).
  - exact (IH Pick).
  - subst name. exact (divmod _ _ _ Lookup).
Qed.
End AguaLPendingTempListPiDiv.
Print Assumptions AguaLPendingTempListPiDiv.reached.
