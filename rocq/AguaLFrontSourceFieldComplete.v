(** Source field bounds discharge the physical payload-read bounds in the
    actual record body. The concrete reader equation is instantiated by the
    separately constructed sub_val execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontReadNatCode AguaLFrontSubBitCode
 AguaLFrontSubRecordCode AguaLFrontSubFieldComplete AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceSubEnd AguaLFrontSourceSubEndWords AguaLFrontSourceSubVal
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberView AguaLFrontSourceRecordMember.
Import ListNotations X64Words AguaL AguaLFrontReadNatCode AguaLFrontSubBitCode
 AguaLFrontSubRecordCode AguaLFrontSubFieldComplete AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceSubEnd AguaLFrontSourceSubEndWords AguaLFrontSourceSubVal
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberView AguaLFrontSourceRecordMember.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceFieldComplete.
Local Opaque word byte U W subValSource.
Theorem source_field_exists p fuel bitName valueName readName s position key value:
 lookup p bitName=Some exactSubBit ->lookup p readName=Some exactReadNat ->
 (forall ready a b c,heap ready=heap s ->
 invoke p(exec p(Datatypes.S fuel))valueName[a;b;c]ready=Ok([subValSource(heap s)a b c],ready)) ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 (position<value<=List.length(frontInput(heap s)))%nat ->
 (List.length(bytes(heap s)243)<Datatypes.S fuel)%nat ->
 exists q t,step p(exec p(Datatypes.S fuel))(subRecordField bitName valueName readName)
 (subMemberState s(MemberField position key value))=Ok(q,t).
Proof.
 intros Bit Read Value Size Bounds Enough.
 assert(Length:List.length(frontInput(heap s))=List.length(bytes(heap s)243))by(unfold frontInput;apply map_length).
 pose proof(sub_end_bound(frontInput(heap s))position key value)as Bound.
 pose proof(sub_end_unsigned(heap s)position key value Size ltac:(lia)ltac:(lia))as Endpoint.
 eapply sub_field_exists with(endpoint:=subValSource(heap s)(W(Z.of_nat position))(W(Z.of_nat(keyCode key)))(W(Z.of_nat value))).
 - exact Bit.
 - exact Read.
 - intro bit;apply Value;reflexivity.
 - cbn[subMemberState setLocs setLoc heap];rewrite Endpoint;lia.
 - cbn[subMemberState setLocs encodeMember viewWords setLoc locals hd tl map Nat.eqb].
   rewrite Endpoint.
   pose proof(U_range(W(Z.of_nat value)))as Range.
   destruct(Z_le_dec 0(Z.of_nat(subEnd(frontInput(heap s))position key value)-U(W(Z.of_nat value))))as[Nonnegative|Negative].
   + apply Nat2Z.inj_lt;rewrite Z2Nat.id by lia;lia.
   + assert(Zero:Z.to_nat(Z.of_nat(subEnd(frontInput(heap s))position key value)-U(W(Z.of_nat value)))=O).
     { destruct(Z.of_nat(subEnd(frontInput(heap s))position key value)-U(W(Z.of_nat value)));cbn;lia. }
     rewrite Zero;lia.
Qed.
End AguaLFrontSourceFieldComplete.
Print Assumptions AguaLFrontSourceFieldComplete.source_field_exists.
