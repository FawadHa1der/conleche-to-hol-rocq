(** A reached value result bounds every subsequent numeric payload read.
    The invocation premise is discharged by the complete actual value reader
    at the concrete checker specialization. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontReadNatCode
 AguaLFrontSubRecordCode AguaLFrontSubRecordClose AguaLFrontSubSlotsComplete.
Import ListNotations X64Words AguaL AguaLFrontReadNatCode
 AguaLFrontSubRecordCode AguaLFrontSubRecordClose AguaLFrontSubSlotsComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubValueComplete.
Local Opaque word byte U W eqb.
Theorem sub_value_exists p fuel valueName readName s endpoint:
 lookup p readName=Some exactReadNat ->
 invoke p(exec p fuel)valueName[locals s 11%nat;locals s 12%nat;locals s 13%nat]s=Ok([endpoint],s) ->
 U endpoint<=Z.of_nat(List.length(bytes(heap s)243)) ->
 (Z.to_nat(U endpoint-U(locals s 13%nat))<fuel)%nat ->
 exists q t,step p(exec p fuel)(subRecordValue valueName readName)s=Ok(q,t).
Proof.
 intros Read Value Bound Enough;unfold subRecordValue;cbn[step evalArgs evalE bind];rewrite Value.
 cbn[bind setLocs hd tl step evalC evalE evalCmp setLoc locals Nat.eqb].
 destruct(U endpoint<=?U(locals s 11%nat));cbn[bind].
 - rewrite sub_record_fail;cbn[bind];eauto.
 - destruct(sub_save_exists p fuel readName(setLoc s 14 endpoint)Read Bound Enough)as[t Save].
   rewrite Save;eauto.
Qed.
End AguaLFrontSubValueComplete.
Print Assumptions AguaLFrontSubValueComplete.sub_value_exists.
