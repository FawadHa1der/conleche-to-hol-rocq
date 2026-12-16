(** nat_divmod reserves two adjacent slices. The first length determines
    the base register of the second, and neither trim advances it. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaPool
  AguaLArenaPoolAddress AguaLFrontPoolRoom AguaLPendingPoolDiv AguaLPendingPoolDivLoops
  AguaLPendingSliceDirect AguaLPendingSliceSingle AguaLPendingSliceBounds
  AguaLPendingSliceGuards AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaPool
  AguaLArenaPoolAddress AguaLFrontPoolRoom AguaLPendingPoolDiv AguaLPendingPoolDivLoops
  AguaLPendingSliceBounds AguaLPendingSliceGuards.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceDiv.
Local Notation P := AguaCheckerSourceProgram.
Definition regs := [5%nat;6%nat].
Definition work :=
  Seq (Seq loops (Call [8%nat] "nat_trim" [Var 4;Var 1]))
    (Call [11%nat] "nat_trim" [Var 6;Var 5]).
Lemma frame : protected regs work = true.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke X64Words.eqb.
Lemma paired m n p :
  U n <= U (free m) -> U p <= U (sub (free m) n) ->
  Capacity m -> Reserved m (add (poolTop m) n) p.
Proof.
  intros First Second Cap.
  pose proof (fits m n Cap First) as Fit.
  pose proof (pool_room_small _ _ _ (proj1 Cap) Fit) as Limit.
  pose proof (fits m (free m) Cap (Z.le_refl _)) as All.
  rewrite sub_unsigned,Z.mod_small in Second by
    (pose proof (U_range n);pose proof (U_range (free m));lia).
  unfold Reserved,PoolRoom. rewrite (pool_slice_tier _ _ Limit),(pool_slice_index _ _ Limit).
  split;[reflexivity|]. rewrite add_unsigned,Z.mod_small by
    (pose proof (U_range n);pose proof (pool_index_bound (poolTop m));unfold wordModulus;lia).
  unfold PoolRoom in All. lia.
Qed.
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
  rewrite (Loc 6%nat (or_intror (or_introl eq_refl))),(Loc 5%nat (or_introl eq_refl)),
    Base,<- Top. apply paired; [rewrite Free;exact First|rewrite Free;exact Second|exact Cap].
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
End AguaLPendingSliceDiv.
