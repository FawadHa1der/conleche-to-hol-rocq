(** Actual successful inductive numeric writes derive the strict decimal
    bound. Constructor and recursor metadata sums therefore preserve their
    unbounded arithmetic meanings once these field origins are connected. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontAcceptedNaturalBound
 AguaLFrontSlotNatCode AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontReadNatCode AguaLFrontReadNatValue
 AguaLFrontInductiveNumCode AguaLFrontInductiveNumExecution AguaLFrontInductiveFieldPutCode
 ScanCursorResult ScanCursorObjectReaders.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSlotNatCode AguaLFrontSkipCode
 AguaLFrontNumEndCode AguaLFrontReadNatCode AguaLFrontReadNatValue AguaLFrontInductiveNumCode
 AguaLFrontInductiveNumExecution AguaLFrontInductiveFieldPutCode ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveArithmeticBounds.
Local Opaque U W word byte add.
Definition Bounded(w:word):Prop:=U w<1000000000000000000.
Theorem ind_num_bound p fuel name s kind base position index reader offset returned final value ending:
 lookup p name=Some exactIndNum->
 lookup p "slot_nat"=Some(exactSlotNat "num_end")->lookup p "num_end"=Some(exactNumEnd "skip_digits")->
 lookup p "skip_digits"=Some(exactSkip decimalClasses)->lookup p "read_nat"=Some exactReadNat->
 lookup p "fld_put"=Some exactIndFieldPut->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->
 (position<index<=List.length(frontInput(heap s)))%nat->
 ScanCursorObjectReaders.natural(frontInput(heap s))index=Success value ending->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name
 [kind;base;W(Z.of_nat position);W(Z.of_nat index);reader;offset]s=Ok(returned,final)->
 Z.of_nat value<1000000000000000000.
Proof.
 intros Lookup Slot Number Digits Read Put Size Bounds Parsed Run.
 destruct(ind_num_execution p fuel name s kind base(W(Z.of_nat position))(W(Z.of_nat index))reader offset returned final
 Lookup Slot Number Digits Read Put Run)as[Returned[Locals[Accepted Heap]]].
 exact(AguaLFrontAcceptedNaturalBound.natural(heap s)position index value ending Size Bounds Parsed Accepted).
Qed.
Theorem add_two a b:Bounded a->Bounded b->U(add a b)=U a+U b.
Proof.
 unfold Bounded;intros A B;rewrite add_unsigned;apply Z.mod_small;
 pose proof(U_range a);pose proof(U_range b);unfold wordModulus;lia.
Qed.
Theorem add_three a b c:Bounded a->Bounded b->Bounded c->U(add(add a b)c)=U a+U b+U c.
Proof.
 intros A B C;rewrite add_unsigned,add_two by assumption;apply Z.mod_small.
 unfold Bounded in *;pose proof(U_range a);pose proof(U_range b);pose proof(U_range c);unfold wordModulus;lia.
Qed.
Theorem add_four a b c d:Bounded a->Bounded b->Bounded c->Bounded d->U(add(add(add a b)c)d)=U a+U b+U c+U d.
Proof.
 intros A B C D;rewrite add_unsigned,add_three by assumption;apply Z.mod_small.
 unfold Bounded in *;pose proof(U_range a);pose proof(U_range b);pose proof(U_range c);pose proof(U_range d);unfold wordModulus;lia.
Qed.
Theorem add_four_nat a b c d:Bounded a->Bounded b->Bounded c->Bounded d->
 Z.to_nat(U(add(add(add a b)c)d))=(Z.to_nat(U a)+Z.to_nat(U b)+Z.to_nat(U c)+Z.to_nat(U d))%nat.
Proof. intros A B C D;rewrite(add_four a b c d A B C D);repeat rewrite Z2Nat.inj_add by(pose proof(U_range a);pose proof(U_range b);pose proof(U_range c);pose proof(U_range d);lia);reflexivity. Qed.
End AguaLFrontInductiveArithmeticBounds.
Print Assumptions AguaLFrontInductiveArithmeticBounds.ind_num_bound.
Print Assumptions AguaLFrontInductiveArithmeticBounds.add_four_nat.
