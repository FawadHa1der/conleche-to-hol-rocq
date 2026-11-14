(** Actual payload-slot updates of sub_rec. Numeric fields retain the exact
    emitted read_nat model, including its long-number sentinel. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontReadNatCode
 AguaLFrontReadNatExecution AguaLFrontSubRecordCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontReadNatCode
 AguaLFrontReadNatExecution AguaLFrontSubRecordCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubSlotsExecution.
Definition subReadModel fuel s slot:=option_map(fun value=>setLoc s slot value)
 (readNatModel fuel(heap s)(locals s 13%nat)(locals s 14%nat)).
Definition subSlotsModel fuel s:=
 if subKey0(locals s 12%nat)then subReadModel fuel s 6 else
 if subKey1(locals s 12%nat)then subReadModel fuel s 7 else
 if eqb(locals s 12%nat)(W 64)then Some(setLoc s 7(locals s 13%nat))else
 if subKey2(locals s 12%nat)then subReadModel fuel s 8 else
 if eqb(locals s 12%nat)(W 34)then subReadModel fuel s 9 else
 if eqb(locals s 12%nat)(W 56)then
 Some(setLoc(setLoc s 7(add(locals s 13%nat)(W 1)))8(sub(locals s 14%nat)(W 1)))else Some s.
Local Opaque word byte U W B UB add sub eqb readNatModel.
Lemma sub_keys0 s:evalC subKeys0 s=Ok(subKey0(locals s 12%nat)).
Proof.
 unfold subKeys0,subKey0;cbn[evalC evalE evalCmp bind];
 destruct(eqb(locals s 12%nat)(W 13)),(eqb(locals s 12%nat)(W 61)),
 (eqb(locals s 12%nat)(W 62)),(eqb(locals s 12%nat)(W 47));reflexivity.
Qed.
Lemma sub_keys1 s:evalC subKeys1 s=Ok(subKey1(locals s 12%nat)).
Proof.
 unfold subKeys1,subKey1;cbn[evalC evalE evalCmp bind];
 destruct(eqb(locals s 12%nat)(W 3)),(eqb(locals s 12%nat)(W 6)),
 (eqb(locals s 12%nat)(W 58)),(eqb(locals s 12%nat)(W 16));reflexivity.
Qed.
Lemma sub_keys2 s:evalC subKeys2 s=Ok(subKey2(locals s 12%nat)).
Proof.
 unfold subKeys2,subKey2;cbn[evalC evalE evalCmp bind];
 destruct(eqb(locals s 12%nat)(W 65)),(eqb(locals s 12%nat)(W 17));reflexivity.
Qed.
Theorem sub_read_slot p fuel name s slot q t:lookup p name=Some exactReadNat ->
 step p(exec p fuel)(Call[slot]name[Var 13;Var 14])s=Ok(q,t) ->
 q=Normal /\ subReadModel fuel s slot=Some t.
Proof.
 intros Name Run;cbn[step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)name[locals s 13%nat;locals s 14%nat]s)as[[values after]|error]eqn:Call;
 cbn[bind]in Run;[|discriminate].
 destruct(read_nat_invoke p fuel name s(locals s 13%nat)(locals s 14%nat)values after Name Call)
 as[value[Model[Values Same]]];subst values after.
 cbn[setLocs hd tl]in Run;inversion Run;subst;split;[reflexivity|].
 unfold subReadModel;rewrite Model;reflexivity.
Qed.
Theorem sub_slots_execution p fuel name s q t:lookup p name=Some exactReadNat ->
 step p(exec p fuel)(subSlots name)s=Ok(q,t) ->q=Normal /\ subSlotsModel fuel s=Some t.
Proof.
 intros Name Run;unfold subSlots in Run;unfold subSlotsModel;cbn[step]in Run;
 rewrite sub_keys0 in Run;cbn[bind]in Run;destruct(subKey0(locals s 12%nat));
 [exact(sub_read_slot p fuel name s 6 q t Name Run)|].
 cbn[step]in Run;rewrite sub_keys1 in Run;cbn[bind]in Run;
 destruct(subKey1(locals s 12%nat));[exact(sub_read_slot p fuel name s 7 q t Name Run)|].
 cbn[step evalC evalE evalCmp bind]in Run;destruct(eqb(locals s 12%nat)(W 64));cbn[bind]in Run.
 - cbn[step evalE bind]in Run;inversion Run;subst;split;reflexivity.
 - cbn[step]in Run;rewrite sub_keys2 in Run;cbn[bind]in Run;
   destruct(subKey2(locals s 12%nat));[exact(sub_read_slot p fuel name s 8 q t Name Run)|].
   cbn[step evalC evalE evalCmp bind]in Run;destruct(eqb(locals s 12%nat)(W 34));cbn[bind]in Run;
   [exact(sub_read_slot p fuel name s 9 q t Name Run)|].
   cbn[step evalC evalE evalCmp bind]in Run;destruct(eqb(locals s 12%nat)(W 56));cbn[bind]in Run;
   cbn[step evalE evalBin bind setLoc locals Nat.eqb]in Run;
   inversion Run;subst;split;reflexivity.
Qed.
End AguaLFrontSubSlotsExecution.
Print Assumptions AguaLFrontSubSlotsExecution.sub_slots_execution.
