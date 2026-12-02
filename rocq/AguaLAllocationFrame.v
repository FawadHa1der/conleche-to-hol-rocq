(** Exact successful workspace allocation footprint. This stronger frame
    preserves both hoist memos and all earlier workspace vectors. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLIwAlloc
 AguaLPinVectorWrites AguaLAllocatedPinVector AguaLHoistFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLIwAlloc
 AguaLPinVectorWrites AguaLHoistFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLAllocationFrame.
Definition frontier m:=readWord m(tier0 1)(W 200).
Record AllocationFrame before after:Prop:={
 allocation_hoist:HoistFrame before after;
 allocation_arrays:forall array,array<>tier0 1->array<>tier0 200->words after array=words before array;
 allocation_controls:forall index,index<>W 200->readWord after(tier0 1)index=readWord before(tier0 1)index;
 allocation_prefix:forall address,U address<U(frontier before)->readWord after(tier0 200)address=readWord before(tier0 200)address;
 allocation_monotone:U(frontier before)<=U(frontier after)
}.
Theorem refl m:AllocationFrame m m.
Proof.
 constructor.
 - apply AguaLHoistFrame.refl.
 - intros;reflexivity.
 - intros;reflexivity.
 - intros;reflexivity.
 - lia.
Qed.
Theorem trans before middle after:AllocationFrame before middle->AllocationFrame middle after->AllocationFrame before after.
Proof.
 intros First Second;constructor.
 - exact(AguaLHoistFrame.trans before middle after(allocation_hoist _ _ First)(allocation_hoist _ _ Second)).
 - intros array Control Workspace;rewrite(allocation_arrays _ _ Second array Control Workspace).
   exact(allocation_arrays _ _ First array Control Workspace).
 - intros index Other;rewrite(allocation_controls _ _ Second index Other);exact(allocation_controls _ _ First index Other).
 - intros address Below;rewrite(allocation_prefix _ _ Second address).
   + exact(allocation_prefix _ _ First address Below).
   + pose proof(allocation_monotone _ _ First);lia.
 - pose proof(allocation_monotone _ _ First);pose proof(allocation_monotone _ _ Second);lia.
Qed.
Local Opaque U W add readWord set64 bound.
Theorem allocated before base amount values after:
 base=frontier before->bound(W 200)(words before(tier0 1))=true->
 U amount=Z.of_nat(List.length values)->U base+U amount<wordModulus->
 Writes base 0 values(iwAllocMemory before base amount)after->AllocationFrame before after.
Proof.
 intros Base Header Count Room Written;constructor.
 - exact(AguaLAllocatedPinVector.frame before base amount values after Written).
 - intros array Control Workspace.
   rewrite(AguaLPinVectorWrites.other _ _ _ _ _ array Written Workspace).
   unfold iwAllocMemory;apply words_set64_other;congruence.
 - intros index Other;unfold readWord at 1.
   rewrite(AguaLPinVectorWrites.other _ _ _ _ _(tier0 1)Written ltac:(discriminate)).
   change(readWord(iwAllocMemory before base amount)(tier0 1)index=readWord before(tier0 1)index).
   unfold iwAllocMemory;apply read_word_set64_index;congruence.
 - intros address Below;apply(AguaLAllocatedPinVector.prefix before base amount values after address Written Count Room).
   rewrite Base;exact Below.
 - unfold frontier at 2;rewrite(AguaLAllocatedPinVector.frontier before base amount values after Written Header),add_unsigned.
   rewrite Z.mod_small by(pose proof(U_range base);pose proof(U_range amount);lia).
   rewrite <-Base;pose proof(U_range amount);lia.
Qed.
End AguaLAllocationFrame.
Print Assumptions AguaLAllocationFrame.allocated.
