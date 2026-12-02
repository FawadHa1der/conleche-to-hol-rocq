(** Readback and source-name transport for an actually allocated and
    successfully written dependency slice of any checked literal length. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaWriteRecord AguaLArenaMemory
 AguaLIwAlloc AguaLPinVectorWrites AguaLPinVectorCompose AguaLPinVectorRead
 AguaLPinVectorMeaning AguaLHoistFrame AguaLArenaNameStores AguaLFrontNameMeaning.
Import ListNotations X64Words AguaL AguaLArenaWriteRecord AguaLArenaMemory
 AguaLIwAlloc AguaLPinVectorWrites AguaLPinVectorCompose AguaLPinVectorRead
 AguaLPinVectorMeaning AguaLArenaNameStores AguaLFrontNameMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLAllocatedPinVector.
Local Opaque U W add readWord set64 bound.
Theorem frame before base amount values after:
 Writes base 0 values(iwAllocMemory before base amount)after->
 AguaLHoistFrame.HoistFrame before after.
Proof.
 intro Run;apply(AguaLHoistFrame.trans before(iwAllocMemory before base amount)after).
 - apply AguaLHoistFrame.control_write;change(73<=200);lia.
 - exact(AguaLPinVectorWrites.frame _ _ _ _ _ Run).
Qed.
Theorem readable before base amount values after position value:
 Writes base 0 values(iwAllocMemory before base amount)after->
 U amount=Z.of_nat(List.length values)->U base+U amount<wordModulus->
 nth_error values position=Some value->
 readWord after(tier0 200)(add base(W(Z.of_nat position)))=value.
Proof.
 intros Run Length Room Found;rewrite <-address_add.
 apply(AguaLPinVectorRead.read base 0 values(iwAllocMemory before base amount)after position value Run).
 - change(U base+Z.of_nat(List.length values)<=wordModulus);lia.
 - exact Found.
Qed.
Theorem named graph before base amount values names after:
 NameStores graph before->Forall2(FrontNameMeaning before)values names->
 Writes base 0 values(iwAllocMemory before base amount)after->
 U amount=Z.of_nat(List.length values)->U base+U amount<wordModulus->
 NamedVector after base names.
Proof.
 intros Stores Related Run Length Room.
 apply(observed graph before after base values names Stores(frame _ _ _ _ _ Run)Related).
 intros position value Found;exact(readable before base amount values after position value Run Length Room Found).
Qed.
Theorem frontier before base amount values after:
 Writes base 0 values(iwAllocMemory before base amount)after->
 bound(W 200)(words before(tier0 1))=true->
 readWord after(tier0 1)(W 200)=add base amount.
Proof.
 intros Run Bound;unfold readWord at 1.
 rewrite(AguaLPinVectorWrites.other _ _ _ _ _(tier0 1)Run ltac:(discriminate)).
 change(readWord(iwAllocMemory before base amount)(tier0 1)(W 200)=add base amount).
 unfold iwAllocMemory;rewrite read_word_set64,eqb_refl,Bound;reflexivity.
Qed.
Theorem prefix before base amount values after query:
 Writes base 0 values(iwAllocMemory before base amount)after->
 U amount=Z.of_nat(List.length values)->U base+U amount<wordModulus->U query<U base->
 readWord after(tier0 200)query=readWord before(tier0 200)query.
Proof.
 intros Run Length Room Below.
 rewrite(outside base 0 values(iwAllocMemory before base amount)after query Run).
 - unfold iwAllocMemory;apply read_word_set64_other;discriminate.
 - intros position Range;intro Same;apply(f_equal U)in Same.
   rewrite(address_unsigned base position ltac:(lia))in Same;lia.
Qed.
End AguaLAllocatedPinVector.
Print Assumptions AguaLAllocatedPinVector.named.
Print Assumptions AguaLAllocatedPinVector.prefix.
