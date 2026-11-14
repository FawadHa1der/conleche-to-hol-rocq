(** Actual field-set and duplicate-field checks precede value validation.
    The bit calculation is the fully proved emitted sub_bit function. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontReadNatCode AguaLFrontSubBitCode
 AguaLFrontSubRecordCode AguaLFrontSubRecordClose AguaLFrontSubRecordContracts AguaLFrontSubRecordValue.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontReadNatCode AguaLFrontSubBitCode
 AguaLFrontSubRecordCode AguaLFrontSubRecordClose AguaLFrontSubRecordContracts AguaLFrontSubRecordValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubRecordField.
Definition subFieldModel fuel value s:=
 let bit:=subBitValue(heap s)(locals s 1%nat)(locals s 12%nat)in let ready:=setLoc s 16 bit in
 if eqb bit(W 0)then Some(Returned subRecordError,ready)else
 if negb(eqb(evalBin BAnd(locals s 5%nat)bit)(W 0))then Some(Returned subRecordError,ready)else
 subValueModel fuel value ready.
Local Opaque word byte U W B UB add eqb evalBin subBitValue.
Theorem sub_record_field p fuel bitName valueName readName m value s q t:
 lookup p bitName=Some exactSubBit ->SubValueContract p valueName m value ->lookup p readName=Some exactReadNat ->
 heap s=m ->step p(exec p fuel)(subRecordField bitName valueName readName)s=Ok(q,t) ->
 subFieldModel fuel value s=Some(q,t) /\ heap t=m.
Proof.
 intros Bit Value Read Heap Run;unfold subRecordField in Run;cbn[step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)bitName[locals s 1%nat;locals s 12%nat]s)as[[values after]|error]eqn:Call;
 cbn[bind]in Run;[|discriminate].
 destruct(sub_bit_invoke p fuel bitName s(locals s 1%nat)(locals s 12%nat)values after Bit Call)as[Values Same].
 subst values after;cbn[setLocs hd tl step evalC evalE evalCmp bind setLoc locals Nat.eqb]in Run.
 unfold subFieldModel;destruct(eqb(subBitValue(heap s)(locals s 1%nat)(locals s 12%nat))(W 0));cbn[bind]in Run.
 - rewrite sub_record_fail in Run;cbn[bind]in Run;inversion Run;subst;split;reflexivity.
 - cbn[step evalC evalE evalCmp bind setLoc locals Nat.eqb]in Run;
   destruct(negb(eqb(evalBin BAnd(locals s 5%nat)(subBitValue(heap s)(locals s 1%nat)(locals s 12%nat)))(W 0)));
   cbn[bind]in Run.
   + rewrite sub_record_fail in Run;cbn[bind]in Run;inversion Run;subst;split;reflexivity.
   + eapply sub_record_value;[exact Value|exact Read|exact Heap|exact Run].
Qed.
End AguaLFrontSubRecordField.
Print Assumptions AguaLFrontSubRecordField.sub_record_field.
