(** The three actual pin blocks form one ordered twenty-one-cell vector.
    Pins are read from the incoming table, which the allocation and writes
    preserve. No injectivity of represented names is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaWriteRecord AguaLArenaMemory AguaLIwAlloc
 AguaLPinVectorWrites AguaLPinVectorCompose AguaLPinVectorRead AguaLHoistFrame AguaLNatPinsA AguaLNatPinsB AguaLNatPinsC.
Import ListNotations X64Words AguaL AguaLArenaWriteRecord AguaLArenaMemory AguaLIwAlloc
 AguaLPinVectorWrites AguaLPinVectorCompose AguaLPinVectorRead.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNatPinsVector.
Definition pinValues m:=AguaLNatPinsA.pinValues m++AguaLNatPinsB.pinValues m++AguaLNatPinsC.pinValues m.
Theorem values_length m:List.length(pinValues m)=21%nat.
Proof. reflexivity. Qed.
Theorem values_a before after:
 words after(tier0 128)=words before(tier0 128)->AguaLNatPinsA.pinValues after=AguaLNatPinsA.pinValues before.
Proof. intro Same;unfold AguaLNatPinsA.pinValues,readWord;rewrite Same;reflexivity. Qed.
Theorem values_b before after:
 words after(tier0 128)=words before(tier0 128)->AguaLNatPinsB.pinValues after=AguaLNatPinsB.pinValues before.
Proof. intro Same;unfold AguaLNatPinsB.pinValues,readWord;rewrite Same;reflexivity. Qed.
Theorem values_c before after:
 words after(tier0 128)=words before(tier0 128)->AguaLNatPinsC.pinValues after=AguaLNatPinsC.pinValues before.
Proof. intro Same;unfold AguaLNatPinsC.pinValues,readWord;rewrite Same;reflexivity. Qed.
Theorem compose before base first second after:
 Writes base 0(AguaLNatPinsA.pinValues(iwAllocMemory before base(W 21)))(iwAllocMemory before base(W 21))first->
 Writes(add base(W 8))0(AguaLNatPinsB.pinValues first)first second->
 Writes(add base(W 15))0(AguaLNatPinsC.pinValues second)second after->
 Writes base 0(pinValues before)(iwAllocMemory before base(W 21))after.
Proof.
 intros A B C.
 assert(Allocated:words(iwAllocMemory before base(W 21))(tier0 128)=words before(tier0 128)).
 { apply words_set64_other;discriminate. }
 assert(First:words first(tier0 128)=words before(tier0 128)).
 { rewrite(AguaLPinVectorWrites.other _ _ _ _ _(tier0 128) A ltac:(discriminate));exact Allocated. }
 assert(Second:words second(tier0 128)=words before(tier0 128)).
 { rewrite(AguaLPinVectorWrites.other _ _ _ _ _(tier0 128) B ltac:(discriminate));exact First. }
 rewrite(values_a before _ Allocated)in A.
 rewrite(values_b before _ First)in B.
 rewrite(values_c before _ Second)in C.
 pose proof(shifted base 8 0 _ _ _ B)as ShiftB.
 pose proof(shifted base 15 0 _ _ _ C)as ShiftC.
 unfold pinValues.
 eapply AguaLPinVectorCompose.append;[exact A|].
 eapply AguaLPinVectorCompose.append;[exact ShiftB|exact ShiftC].
Qed.
Theorem readable before base after position value:
 Writes base 0(pinValues before)(iwAllocMemory before base(W 21))after->
 U base+21<wordModulus->nth_error(pinValues before)position=Some value->
 readWord after(tier0 200)(add base(W(Z.of_nat position)))=value.
Proof.
 intros Run Room Found;rewrite <-address_add.
 exact(AguaLPinVectorRead.read base 0(pinValues before)(iwAllocMemory before base(W 21))after position value
  Run ltac:(rewrite values_length;change(U base+21<=wordModulus);lia)Found).
Qed.
Theorem frontier before base after:
 Writes base 0(pinValues before)(iwAllocMemory before base(W 21))after->
 bound(W 200)(words before(tier0 1))=true->
 readWord after(tier0 1)(W 200)=add base(W 21).
Proof.
 intros Run Bound;unfold readWord at 1.
 rewrite(AguaLPinVectorWrites.other _ _ _ _ _(tier0 1) Run ltac:(discriminate)).
 change(readWord(iwAllocMemory before base(W 21))(tier0 1)(W 200)=add base(W 21)).
 unfold iwAllocMemory;rewrite read_word_set64,eqb_refl,Bound;reflexivity.
Qed.
Theorem prefix before base after query:
 Writes base 0(pinValues before)(iwAllocMemory before base(W 21))after->
 U base+21<wordModulus->U query<U base->
 readWord after(tier0 200)query=readWord before(tier0 200)query.
Proof.
 intros Run Room Below.
 rewrite(outside base 0(pinValues before)(iwAllocMemory before base(W 21))after query Run).
 - unfold iwAllocMemory;apply read_word_set64_other;discriminate.
 - intros position Range;rewrite values_length in Range.
   intro Same;apply(f_equal U)in Same.
   rewrite(address_unsigned base position ltac:(lia))in Same;lia.
Qed.
Theorem frame before base after:
 Writes base 0(pinValues before)(iwAllocMemory before base(W 21))after->
 AguaLHoistFrame.HoistFrame before after.
Proof.
 intro Run;apply(AguaLHoistFrame.trans before(iwAllocMemory before base(W 21))after).
 - apply AguaLHoistFrame.control_write;change(73<=200);lia.
 - exact(AguaLPinVectorWrites.frame _ _ _ _ _ Run).
Qed.
End AguaLNatPinsVector.
Print Assumptions AguaLNatPinsVector.compose.
Print Assumptions AguaLNatPinsVector.readable.
Print Assumptions AguaLNatPinsVector.frontier.
Print Assumptions AguaLNatPinsVector.prefix.
