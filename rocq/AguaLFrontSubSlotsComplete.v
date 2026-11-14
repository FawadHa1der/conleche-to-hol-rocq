(** Actual record payload assignments construct every reached read_nat
    invocation; numeric sentinel behavior remains the actual word result. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontReadNatCode AguaLFrontReadNatValue
 AguaLFrontReadNatInvocation AguaLFrontSubRecordCode AguaLFrontSubSlotsExecution AguaLFrontSubRecordSave.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontReadNatCode AguaLFrontReadNatValue
 AguaLFrontReadNatInvocation AguaLFrontSubRecordCode AguaLFrontSubSlotsExecution AguaLFrontSubRecordSave.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubSlotsComplete.
Local Opaque word byte U W add sub eqb readNatValue.
Theorem sub_slots_exists p fuel name s:
 lookup p name=Some exactReadNat ->
 U(locals s 14%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 (Z.to_nat(U(locals s 14%nat)-U(locals s 13%nat))<fuel)%nat ->
 exists t,step p(exec p fuel)(subSlots name)s=Ok(Normal,t).
Proof.
 intros Name Bound Enough;unfold subSlots;cbn[step];rewrite sub_keys0;cbn[bind].
 destruct(subKey0(locals s 12%nat));[|cbn[step];rewrite sub_keys1;cbn[bind];destruct(subKey1(locals s 12%nat))].
 all:try (cbn[step evalArgs evalE bind];rewrite(read_nat_invocation_complete p fuel name s(locals s 13%nat)(locals s 14%nat)Name Bound Enough);
  cbn[bind setLocs hd tl];eauto;fail).
 cbn[step evalC evalE evalCmp bind];destruct(eqb(locals s 12%nat)(W 64));cbn[bind];[cbn[step evalE bind];eauto|].
 cbn[step];rewrite sub_keys2;cbn[bind];destruct(subKey2(locals s 12%nat)).
 - cbn[step evalArgs evalE bind];rewrite(read_nat_invocation_complete p fuel name s(locals s 13%nat)(locals s 14%nat)Name Bound Enough);
   cbn[bind setLocs hd tl];eauto.
 - cbn[step evalC evalE evalCmp bind];destruct(eqb(locals s 12%nat)(W 34));cbn[bind].
   + cbn[step evalArgs evalE bind];rewrite(read_nat_invocation_complete p fuel name s(locals s 13%nat)(locals s 14%nat)Name Bound Enough);
     cbn[bind setLocs hd tl];eauto.
   + cbn[step evalC evalE evalCmp bind];destruct(eqb(locals s 12%nat)(W 56));
     cbn[bind step evalE evalBin setLoc locals Nat.eqb];eauto.
Qed.
Theorem sub_save_exists p fuel name s:
 lookup p name=Some exactReadNat ->
 U(locals s 14%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 (Z.to_nat(U(locals s 14%nat)-U(locals s 13%nat))<fuel)%nat ->
 exists t,step p(exec p fuel)(subRecordSave name)s=Ok(Normal,t).
Proof.
 intros Name Bound Enough;destruct(sub_slots_exists p fuel name s Name Bound Enough)as[t Slots].
 unfold subRecordSave;cbn[step];rewrite Slots;cbn[bind step evalE];eauto.
Qed.
End AguaLFrontSubSlotsComplete.
Print Assumptions AguaLFrontSubSlotsComplete.sub_save_exists.
