(** At the first physical cap_check instruction the table reads for every
    slot and tail test already give the exact lengths used by the inlined
    interpreter. The native body is still to execute. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Memory X64CheckACapInput
  AguaL AguaLTable AguaLTableFacts AguaLHeapView AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalTableState AguaLCapacityWords AguaLCapacity
  AguaLCheckLoadedCapacity AguaCheckerInlinedProgram AguaCheckerCapacityStage
  AguaCheckerTable.
Import ListNotations X64Words X64 X64Memory X64CheckACapInput
  AguaLTable AguaLTableFacts AguaLHeapView AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalTableState AguaLCapacityWords AguaLCapacity
  AguaLCheckLoadedCapacity.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Module X64LoadedCapCheck.

Definition tails := [AguaL.tier0 1; AguaL.tier0 67; AguaL.tier0 68;
  AguaL.tier0 0; AguaL.Tiered 0 true].
Lemma slot_domains :
  forallb (fun slot => dom64 checkerTable (capacityArray slot)) checkerCapacitySlots = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail_domains : forallb (dom64 checkerTable) tails = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque checkerTable checkerCapacitySlots loaded binaryLength AguaCheckerInlinedProgram.

Definition lengthRead d a w :=
  load 8 (dmem d) (descriptor d (AguaLTable.len64 checkerTable a)) = Some (U w).

Lemma represented_length G m d a :
  layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) ->
  dom64 checkerTable a = true -> lengthRead d a (AguaL.len64 m a).
Proof.
  intros Table Memory Register Domain.
  unfold lengthRead. rewrite <- Table in Domain |- *.
  rewrite (@descriptor_table_cell G d _ Register).
  destruct (@table_pos64_bounds _ _ Domain) as [_ Position].
  unfold AguaLTable.len64, AguaL.len64.
  rewrite (mem_size64 Memory a Domain). exact (mem_length Memory Position).
Qed.

Definition guardReady d slot :=
  lengthRead d (capacityArray slot) (binaryLength (capacityArray slot)) /\
  capacityWordTest (capacityCons slot) (binaryLength (capacityArray slot)) = false.

Theorem at_cap_guard_reads b G input pins origin s :
  layoutTable G = checkerTable -> AtCapCheck b G (loaded input pins) origin s ->
  Forall (guardReady (machine s)) checkerCapacitySlots /\
  Forall (fun a => lengthRead (machine s) a (binaryLength a)) tails /\
  (forall fuel, AguaL.run AguaCheckerInlinedProgram (Datatypes.S fuel) "cap_check"
     [] (loaded input pins) = AguaL.Ok ([W 0],loaded input pins)).
Proof.
  intros Table Entry.
  pose proof (cap_memory b G _ origin s Entry) as Memory.
  pose proof (cap_table b G _ origin s Entry) as Register.
  assert (Read : forall a, dom64 checkerTable a = true ->
    lengthRead (machine s) a (binaryLength a)).
  { intros a Domain. rewrite <- (length_loaded input pins a).
    exact (represented_length G _ _ a Table Memory Register Domain). }
  split.
  - apply Forall_forall. intros slot Member. split.
    + apply Read. pose proof slot_domains as Domains.
      exact (proj1 (forallb_forall _ _) Domains slot Member).
    + apply negb_true_iff. exact (proj1 (forallb_forall _ _) slots_pass slot Member).
  - split; [|apply run_loaded_capacity].
    apply Forall_forall. intros a Member. apply Read.
    exact (proj1 (forallb_forall _ _) tail_domains a Member).
Qed.
End X64LoadedCapCheck.
Print Assumptions X64LoadedCapCheck.at_cap_guard_reads.
