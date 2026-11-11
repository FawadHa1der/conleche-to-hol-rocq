(** Exact capacity-stage shape from ConAgua/Checker/Entry.lean.  The finite
    checked checker instance supplies its 181 array/tier descriptors. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLCapacityWords.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLCapacityWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCapacity.

Record capacitySlot := CapacitySlot { capacityArray : tiered; capacityCons : bool }.
Definition capacityLength a :=
  if hi a then Len64T (arr a) (Const (W 1)) else Len64 (arr a).
Definition capacityCondition slot :=
  if capacityCons slot then
    Compare Ule (Const (W 2305843009213693934))
      (Binary BSub (capacityLength (capacityArray slot)) (Const (W 18)))
  else Compare Ule (Const (W 4611686018427387904))
      (capacityLength (capacityArray slot)).
Definition capacityTailConditions :=
  [Compare Ult (Len64 1) (Const (W 256));
   Compare Eq (Len64 67) (Const (W 0));
   Compare Eq (Len64 68) (Const (W 0));
   Compare Ule (Const (W 1099511627776)) (Len64 0);
   Compare Ule (Const (W 1099511627776)) (Len64T 0 (Const (W 1)))].
Definition capacityBody slots :=
  guards (W 576) (map capacityCondition slots ++ capacityTailConditions) (Return [Const (W 0)]).
Definition capacityFunction slots := FunDecl 0 0 (capacityBody slots).
Definition CapacitySlotW m slot :=
  U (len64 m (capacityArray slot)) < 4611686018427387904 /\
  (capacityCons slot = true -> SlotBounds (len64 m (capacityArray slot))).
Definition CapacityTailW m :=
  256 <= Z.of_nat (List.length (words m (tier0 1))) /\
  len64 m (tier0 67) <> W 0 /\ len64 m (tier0 68) <> W 0 /\
  U (len64 m (tier0 0)) < 1099511627776 /\
  U (len64 m (Tiered 0 true)) < 1099511627776.
Definition CapacitiesW slots m := Forall (CapacitySlotW m) slots /\ CapacityTailW m.

Lemma capacity_length_eval a s : evalE (capacityLength a) s = Ok (len64 (heap s) a).
Proof. destruct a as [a []]; reflexivity. Qed.
Lemma capacity_tier_one a : tierA a (W 1)=Tiered a true.
Proof. reflexivity. Qed.

Local Opaque U W sub len64.

Lemma capacity_condition_eval slot s : evalC (capacityCondition slot) s =
  Ok (capacityWordTest (capacityCons slot) (len64 (heap s) (capacityArray slot))).
Proof.
  unfold capacityCondition; destruct (capacityCons slot);
    cbn [evalC evalE bind]; rewrite capacity_length_eval;
    cbn [bind evalE evalBin evalCmp capacityWordTest slotCapacity];
    rewrite ?capacity_lo_unsigned,?capacity_high_unsigned; reflexivity.
Qed.

Lemma capacity_condition_pass slot s : evalC (capacityCondition slot) s = Ok false ->
  CapacitySlotW (heap s) slot.
Proof.
  rewrite capacity_condition_eval; intro Pass; injection Pass as Pass.
  exact (@capacity_word_test_false (capacityCons slot) (len64 (heap s) (capacityArray slot)) Pass).
Qed.

Lemma capacity_tail_pass s :
  Forall (fun c => evalC c s = Ok false) capacityTailConditions -> CapacityTailW (heap s).
Proof.
  intro Pass; unfold capacityTailConditions in Pass.
  inversion Pass as [|c0 cs0 H1 Rest0]; subst.
  inversion Rest0 as [|c1 cs1 H2 Rest1]; subst.
  inversion Rest1 as [|c2 cs2 H3 Rest2]; subst.
  inversion Rest2 as [|c3 cs3 H4 Rest3]; subst.
  inversion Rest3 as [|c4 cs4 H5 Rest4]; subst.
  unfold CapacityTailW.
  cbn [evalC evalE bind evalCmp] in H1,H2,H3,H4,H5.
  rewrite capacity_tier_one in H5.
  rewrite U_W,Z.mod_small in H1,H4,H5 by (unfold wordModulus; lia).
  injection H1 as H1; injection H2 as H2; injection H3 as H3;
    injection H4 as H4; injection H5 as H5.
  apply Z.ltb_ge in H1; apply eqb_false in H2; apply eqb_false in H3;
    apply Z.leb_gt in H4; apply Z.leb_gt in H5.
  pose proof (observed_length_le (tier0 1) (heap s)); repeat split; auto; lia.
Qed.

Theorem capacity_body_success p k slots s r t :
  step p k (capacityBody slots) s = Ok (r,t) ->
  r = Returned [W 0] /\ t = s /\ CapacitiesW slots (heap s).
Proof.
  intro Run; apply guards_success in Run; destruct Run as [Pass Run].
  cbn [step evalArgs evalE bind] in Run; inversion Run; subst.
  apply Forall_app in Pass; destruct Pass as [Slots Tail].
  split; [reflexivity|split; [reflexivity|split]].
  - apply Forall_forall; intros x Member; apply capacity_condition_pass.
    eapply Forall_forall in Slots; [exact Slots|apply in_map; exact Member].
  - apply capacity_tail_pass; exact Tail.
Qed.

Print Assumptions capacity_body_success.
End AguaLCapacity.
