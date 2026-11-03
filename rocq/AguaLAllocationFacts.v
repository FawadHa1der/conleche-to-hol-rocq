(** Finite allocation facts required by source-local simulation: allocated
    registers are injective and avoid the compiler's reserved registers. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 X64Frames X64RegFrame AguaLCompileContext AguaLCommandRegisters AguaLCompileStmt
  AguaLLocalTarget AguaLAssignmentCommand.
Import ListNotations X64 X64Frames X64RegFrame AguaLCompileContext AguaLCommandRegisters AguaLCompileStmt
  AguaLLocalTarget AguaLAssignmentCommand.
Set Implicit Arguments.
Module AguaLAllocationFacts.
Record AllocationGood c : Prop := {
  allocation_injective : NoDup (map (@snd nat reg) (allocation c));
  allocation_reserved : forall x r,lookupAlloc x (allocation c)=Some r ->
    ~scratch r /\ r<>RSP /\ r<>R15 /\ (tierVariable c<>None -> r<>RSI)
}.
Lemma pair_value_unique al x y r : NoDup (map (@snd nat reg) al) -> In (x,r) al -> In (y,r) al -> x=y.
Proof.
  induction al as [|[z q] rest IH]; cbn [map In]; [tauto|].
  intros ND X Y; inversion ND as [|? ? Not Rest]; subst.
  destruct X as [Eq|X],Y as [Eq'|Y].
  - inversion Eq; inversion Eq'; congruence.
  - inversion Eq; subst z q; exfalso; apply Not; apply in_map_iff; exists (y,r); auto.
  - inversion Eq'; subst z q; exfalso; apply Not; apply in_map_iff; exists (x,r); auto.
  - apply IH; assumption.
Qed.
Lemma allocation_lookup_injective c x y r : AllocationGood c ->
  lookupAlloc x (allocation c)=Some r -> lookupAlloc y (allocation c)=Some r -> x=y.
Proof. intros Good X Y; eapply pair_value_unique; [exact (allocation_injective Good)|eapply lookupAlloc_member,X|eapply lookupAlloc_member,Y]. Qed.
Lemma allocated_assignment_free c assigned x r : AllocationGood c -> lookupAlloc x (allocation c)=Some r -> ~assignmentRegisters c assigned r.
Proof.
  intros Good Alloc; destruct (@allocation_reserved c Good x r Alloc) as [Scratch [Stack [Table Tier]]].
  intros [Pool|[S|[Cache Eq]]].
  - eapply allocated_not_pool; [exact Alloc| | | |exact Pool]; intro Eq; subst r; apply Scratch; unfold scratch; auto.
  - apply Scratch,S.
  - apply Tier; [intro NoTier; unfold cachedVariable in Cache; rewrite NoTier in Cache; discriminate|exact Eq].
Qed.
Lemma distinct_local_register_free c x y r : AllocationGood c -> x<>y -> lookupAlloc y (allocation c)=Some r -> ~localRegisters c x r.
Proof.
  intros Good Neq Alloc; unfold localRegisters; destruct (lookupAlloc x (allocation c)) as [q|] eqn:X; [|tauto].
  unfold oneReg; intro Eq; subst q; apply Neq; eapply allocation_lookup_injective; eauto.
Qed.
Lemma assignment_stack_free c x : ~assignmentRegisters c x RSP.
Proof.
  intros [Pool|[Scratch|[_ Eq]]].
  - destruct (@pool_no_reserved c RSP Pool) as [Not _]; apply Not; reflexivity.
  - unfold scratch in Scratch; intuition discriminate.
  - unfold oneReg in Eq; discriminate.
Qed.
Lemma local_stack_free c x : AllocationGood c -> ~localRegisters c x RSP.
Proof.
  intros Good; unfold localRegisters; destruct (lookupAlloc x (allocation c)) as [r|] eqn:X; [|tauto].
  unfold oneReg; intro Eq; subst r; destruct (@allocation_reserved c Good x RSP X) as [_ [Not _]]; apply Not; reflexivity.
Qed.
Print Assumptions allocated_assignment_free.
End AguaLAllocationFacts.
