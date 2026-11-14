(** Actual field-mask and duplicate checks followed by complete payload
    evaluation. No decision-tree execution is supplied as a premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontReadNatCode
 AguaLFrontSubBitCode AguaLFrontSubBitComplete AguaLFrontSubRecordCode
 AguaLFrontSubRecordClose AguaLFrontSubValueComplete.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontReadNatCode
 AguaLFrontSubBitCode AguaLFrontSubBitComplete AguaLFrontSubRecordCode
 AguaLFrontSubRecordClose AguaLFrontSubValueComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubFieldComplete.
Local Opaque word byte U W eqb evalBin subBitValue.
Theorem sub_field_exists p fuel bitName valueName readName s endpoint:
 lookup p bitName=Some exactSubBit ->lookup p readName=Some exactReadNat ->
 (forall bit,invoke p(exec p(Datatypes.S fuel))valueName
 [locals s 11%nat;locals s 12%nat;locals s 13%nat](setLoc s 16 bit)=Ok([endpoint],setLoc s 16 bit)) ->
 U endpoint<=Z.of_nat(List.length(bytes(heap s)243)) ->
 (Z.to_nat(U endpoint-U(locals s 13%nat))<Datatypes.S fuel)%nat ->
 exists q t,step p(exec p(Datatypes.S fuel))(subRecordField bitName valueName readName)s=Ok(q,t).
Proof.
 intros Bit Read Value Bound Enough;unfold subRecordField;cbn[step evalArgs evalE bind].
 rewrite(sub_bit_complete p fuel bitName s(locals s 1%nat)(locals s 12%nat)Bit).
 cbn[bind setLocs hd tl step evalC evalE evalCmp setLoc locals Nat.eqb].
 destruct(eqb(subBitValue(heap s)(locals s 1%nat)(locals s 12%nat))(W 0));cbn[bind].
 - rewrite sub_record_fail;cbn[bind];eauto.
 - cbn[step evalC evalE evalCmp bind setLoc locals Nat.eqb].
   destruct(negb(eqb(evalBin BAnd(locals s 5%nat)(subBitValue(heap s)(locals s 1%nat)(locals s 12%nat)))(W 0)));cbn[bind].
   + rewrite sub_record_fail;cbn[bind];eauto.
   + eapply sub_value_exists;[exact Read|apply Value|exact Bound|exact Enough].
Qed.
End AguaLFrontSubFieldComplete.
Print Assumptions AguaLFrontSubFieldComplete.sub_field_exists.
