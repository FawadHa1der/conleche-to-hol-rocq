(** Capacity-stage refinement, including the conversion from modulo-2^64
    observations to actual list lengths.  The finite checker instance must
    establish membership of the tail's four arrays in its checked slots. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLCapacityWords AguaLCapacity.
Import ListNotations X64Words AguaL AguaLStage AguaLCapacityWords AguaLCapacity.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCapacityStage.

Definition CapacityFits slots m := forall a, In a (map capacityArray slots) ->
  Z.of_nat (List.length (words m a)) < wordModulus.
Definition CapacitySlotN m slot :=
  Z.of_nat (List.length (words m (capacityArray slot))) < 4611686018427387904 /\
  (capacityCons slot = true ->
    18 <= Z.of_nat (List.length (words m (capacityArray slot))) /\
    Z.of_nat (List.length (words m (capacityArray slot))) < 2305843009213693952).
Definition CapacityTailN m :=
  256 <= Z.of_nat (List.length (words m (tier0 1))) /\
  1 <= Z.of_nat (List.length (words m (tier0 67))) /\
  1 <= Z.of_nat (List.length (words m (tier0 68))) /\
  Z.of_nat (List.length (words m (tier0 0))) < 1099511627776 /\
  Z.of_nat (List.length (words m (Tiered 0 true))) < 1099511627776.
Definition CapacitiesN slots m := Forall (CapacitySlotN m) slots /\ CapacityTailN m.
Definition CapacityTailIncluded slots :=
  Forall (fun a => In a (map capacityArray slots))
    [tier0 67;tier0 68;tier0 0;Tiered 0 true].

Lemma capacity_slots_natural slots m : CapacityFits slots m ->
  Forall (CapacitySlotW m) slots -> Forall (CapacitySlotN m) slots.
Proof.
  intros Fit Checks; apply Forall_forall; intros x Member.
  apply Forall_forall with (x:=x) in Checks; [|exact Member].
  unfold CapacitySlotW,SlotBounds in Checks; unfold CapacitySlotN.
  rewrite observed_length_fit in Checks; [exact Checks|apply Fit; apply in_map; exact Member].
Qed.

Lemma capacity_nonempty a m : len64 m a <> W 0 ->
  1 <= Z.of_nat (List.length (words m a)).
Proof.
  intro Nonzero; destruct (words m a) eqn:Empty; [exfalso; apply Nonzero; unfold len64; rewrite Empty; reflexivity|].
  cbn [List.length]; lia.
Qed.

Theorem capacities_natural slots m : CapacityTailIncluded slots -> CapacityFits slots m ->
  CapacitiesW slots m -> CapacitiesN slots m.
Proof.
  intros Included Fit [Slots [Ctl [Decl [Dlp [Pool Pool1]]]]]; split.
  - apply capacity_slots_natural; assumption.
  - unfold CapacityTailN; split; [exact Ctl|split].
    + apply capacity_nonempty; exact Decl.
    + split; [apply capacity_nonempty; exact Dlp|split].
      * rewrite observed_length_fit in Pool; [exact Pool|apply Fit; eapply Forall_forall in Included; [exact Included|simpl; auto]].
      * rewrite observed_length_fit in Pool1; [exact Pool1|apply Fit; eapply Forall_forall in Included; [exact Included|simpl; auto]].
Qed.

Theorem capacity_invoke_success p name slots fuel s vs t :
  lookup p name = Some (capacityFunction slots) ->
  invoke p (exec p fuel) name [] s = Ok (vs,t) ->
  vs = [W 0] /\ t = s /\ CapacitiesW slots (heap s).
Proof.
  intros Lookup Run; apply invoke_body with (fd:=capacityFunction slots) in Run; [|exact Lookup].
  destruct Run as [r [u [Body [Result State]]]].
  destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (capacityBody slots) (AguaL.State (heap s) (localsInit [])) = Ok (r,u)) in Body.
  apply capacity_body_success in Body; destruct Body as [Signal [Same Bounds]].
  subst r u; cbn [retVal heap] in Result,State,Bounds; subst vs t.
  destruct s; cbn [heap locals] in *; split; [reflexivity|split; [reflexivity|exact Bounds]].
Qed.

Theorem capacity_stage p name slots : lookup p name = Some (capacityFunction slots) ->
  CapacityTailIncluded slots ->
  StageSpec p name (CapacityFits slots)
    (fun values m => values = [W 0] /\ CapacitiesN slots m).
Proof.
  intros Lookup Included fuel s vs t Run.
  destruct (@capacity_invoke_success p name slots fuel s vs t Lookup Run) as [Values [Same Bounds]].
  subst t; split; [reflexivity|intro Fit; split; [exact Values|]].
  apply capacities_natural; assumption.
Qed.

Print Assumptions capacity_invoke_success.
End AguaLCapacityStage.
