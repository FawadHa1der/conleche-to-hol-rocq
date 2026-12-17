(** The singleton producer on check_a writes its narrow argument.
    The same proof covers a reached store before publication and a
    reached interner call after publication. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLArenaPool
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempListProducers AguaLPendingTempListFresh AguaLPendingTempHandles
  AguaLPendingPoolLists AguaLPendingWorkerPoolCursor AguaLPendingScratchPool
  AguaLPendingTempListAfterTagged AguaLPendingSliceBounds AguaLPendingTempListAfterHigh AguaLPendingTempListAfterTier
  AguaLPendingTempListScratchStrings AguaLBce AguaLBceFacts AguaLBcePostContract
  AguaLBcePost AguaLPendingSliceCopies AguaCheckerSourcePart048 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLArenaPool
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempListProducers AguaLPendingTempListFresh AguaLPendingTempHandles
  AguaLBceFacts AguaLBcePostContract AguaLBcePost.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchOne.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U exec invoke abiFuelM.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Lemma entry k args m : At "str_ls1" (Datatypes.S k) (body AguaCheckerSourceFn1549)
  (State m (localsInit args)) -> AguaLPendingWorkerPoolCursor.Hot m.
Proof.
  intro Path.
  pose proof (AguaLPendingTempListAfterHigh.high _ _ _ _ _ _ Path eq_refl) as Hot.
  change (poolTier (poolTop m) = W 1) in Hot.
  destruct (AguaLPendingTempListAfterTier.capacity _ _ _ _ _ _ Path eq_refl)
    as [[_ Small] [Room _]].
  split;[exact Small|]. split;[exact Hot|].
  change (U (poolIndex (poolTop m)) <=
    Z.of_nat (List.length (words m (tierA 0 (poolTier (poolTop m)))))) in Room.
  rewrite Hot in Room. exact Room.
Qed.
Lemma reached owner n c s : At owner n c s ->
  owner = "str_ls1" -> match n with O => True | Datatypes.S k => Scope k c s end.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup]; intro Which.
  - discriminate Which.
  - exact (proj1 (IH Which)).
  - exact (proj2 (IH Which) mid Prefix).
  - specialize (IH Which value Guard). destruct value;exact IH.
  - exact (IH Which k s).
  - destruct k;[exact I|exact (IH Which)].
  - subst f. rewrite AguaLPendingPoolLists.str_code in Lookup. injection Lookup as Eq. subst fd.
    destruct k as [|k];[exact I|].
    exact (AguaLPendingTempListProducers.one _ _ _
      (entry _ _ _ (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args AguaLPendingPoolLists.str_code))
      (AguaLPendingTempListScratchStrings.argument _ _ _ _ _ _ _ _ Path Args)).
Qed.
Theorem payload k outputs args s o n :
  At "str_ls1" (Datatypes.S k) (Call outputs "intern_ls" args) s ->
  evalArgs args s = Ok [o;n] -> Payload (heap s) o n.
Proof. intro Path. exact (reached _ _ _ _ Path eq_refl eq_refl o n). Qed.
Fixpoint source c := match c with
  | Seq a b | Ite _ a b => source a && source b
  | While _ a => source a
  | St64T _ _ _ (Var j) => Nat.eqb j 0
  | St64T _ _ _ _ => false
  | _ => true
  end.
Definition Good c s :=
  AguaLPendingSliceCopies.unwritten 0 c = true /\ source c = true /\ Low (locals s 0).
Lemma keep k c s t : Good c s -> step P (exec P k) c s = Ok (Normal,t) -> Low (locals t 0).
Proof.
  intros [Free [_ Small]] Run.
  pose proof (@fsound_stepExec P k c s AguaLBce.empty Normal t Run (holds_empty _)) as Post.
  rewrite (post_locals Post 0%nat (AguaLPendingSliceCopies.outside _ _ Free)). exact Small.
Qed.
Lemma pair a b s : Good (Seq a b) s -> Good a s /\ Good b s.
Proof.
  intros [Free [Both Small]].
  destruct (AguaLPendingTempListAfterTagged.separate 0%nat a b Free) as [A B].
  cbn [source] in Both. apply andb_true_iff in Both as [X Y].
  exact (conj (conj A (conj X Small)) (conj B (conj Y Small))).
Qed.
Lemma location owner n c s : At owner n c s -> owner = "str_ls1" -> Good c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup]; intro Which.
  - discriminate Which.
  - exact (proj1 (pair _ _ _ (IH Which))).
  - destruct (pair _ _ _ (IH Which)) as [A [B [Y _]]].
    exact (conj B (conj Y (keep _ _ _ _ A Prefix))).
  - assert (Both : Good (Seq a b) s) by exact (IH Which).
    destruct (pair _ _ _ Both) as [A B]. destruct value;assumption.
  - exact (IH Which).
  - pose proof (IH Which) as Start. destruct Start as [F [S _]].
    exact (conj F (conj S (keep _ _ _ _ (IH Which) Body))).
  - subst f. rewrite AguaLPendingPoolLists.str_code in Lookup. injection Lookup as Eq. subst fd.
    split;[reflexivity|]. split;[reflexivity|].
    exact (AguaLPendingTempListScratchStrings.argument _ _ _ _ _ _ _ _ Path Args).
Qed.
Theorem store k a u j e s x :
  At "str_ls1" k (St64T a u j e) s -> evalE e s = Ok x -> Low x.
Proof.
  intros Path Eval. destruct (location _ _ _ _ Path eq_refl) as [_ [Shape Width]].
  destruct e as [w|y|op l d|z i|z i|z|z|cmp l d|data i|g|z tier i|z tier|src i|z tier i|z tier i hi];
      try discriminate Shape.
  change (Nat.eqb y 0 = true) in Shape. apply Nat.eqb_eq in Shape. subst y.
  cbn [evalE] in Eval. injection Eval as Eq. subst x. exact Width.
Qed.
End Actual.
End AguaLPendingTempListScratchOne.
Print Assumptions AguaLPendingTempListScratchOne.payload AguaLPendingTempListScratchOne.store.
