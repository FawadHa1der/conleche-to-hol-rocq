(** Successful field steps preserve the record configuration and physical
    heap while advancing to the actual validated endpoint. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSubSlotsExecution AguaLFrontSubSlotsFrame
 AguaLFrontSubRecordSave AguaLFrontSubRecordValue AguaLFrontSubRecordField AguaLFrontSubBitCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSubSlotsExecution AguaLFrontSubSlotsFrame
 AguaLFrontSubRecordSave AguaLFrontSubRecordValue AguaLFrontSubRecordField AguaLFrontSubBitCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubRecordFrame.
Lemma sub_save_configuration fuel s t:subSaveModel fuel s=Some t ->
 locals t 1%nat=locals s 1%nat /\ locals t 2%nat=locals s 2%nat.
Proof.
 unfold subSaveModel;destruct(subSlotsModel fuel s)as[slots|]eqn:Slots;cbn[option_map];intro Model;[|discriminate].
 inversion Model;subst;cbn[subSaveState setLoc locals Nat.eqb].
 destruct(sub_slots_frame fuel s slots Slots)as[_ Frame];split;apply Frame;repeat split;discriminate.
Qed.
Theorem sub_value_normal fuel value s t:subValueModel fuel value s=Some(Normal,t) ->
 U(locals s 11%nat)<U(value(locals s 11%nat)(locals s 12%nat)(locals s 13%nat)) /\
 locals t 3%nat=value(locals s 11%nat)(locals s 12%nat)(locals s 13%nat) /\
 locals t 4%nat=W 0 /\ heap t=heap s /\
 locals t 1%nat=locals s 1%nat /\ locals t 2%nat=locals s 2%nat.
Proof.
 unfold subValueModel;set(endpoint:=value(locals s 11%nat)(locals s 12%nat)(locals s 13%nat)).
 destruct(U endpoint<=?U(locals s 11%nat))eqn:Progress;[discriminate|].
 destruct(subSaveModel fuel(setLoc s 14 endpoint))as[next|]eqn:Save;cbn[option_map];intro Model;[|discriminate].
 inversion Model;subst next;apply Z.leb_gt in Progress.
 destruct(sub_save_control _ _ _ Save)as[Cursor[Want Seen]].
 pose proof(sub_save_heap _ _ _ Save)as Heap.
 destruct(sub_save_configuration _ _ _ Save)as[Kind Required].
 cbn[setLoc locals Nat.eqb heap]in Cursor,Want,Heap,Kind,Required;repeat split;assumption.
Qed.
Theorem sub_field_normal fuel value s t:subFieldModel fuel value s=Some(Normal,t) ->
 U(locals s 11%nat)<U(value(locals s 11%nat)(locals s 12%nat)(locals s 13%nat)) /\
 locals t 3%nat=value(locals s 11%nat)(locals s 12%nat)(locals s 13%nat) /\
 locals t 4%nat=W 0 /\ heap t=heap s /\
 locals t 1%nat=locals s 1%nat /\ locals t 2%nat=locals s 2%nat.
Proof.
 unfold subFieldModel.
 destruct(eqb(subBitValue(heap s)(locals s 1%nat)(locals s 12%nat))(W 0));[discriminate|].
 destruct(negb(eqb(X64CompilerBin.evalBin BAnd(locals s 5%nat)
 (subBitValue(heap s)(locals s 1%nat)(locals s 12%nat)))(W 0)));[discriminate|].
 intro Model;pose proof(sub_value_normal _ _ _ _ Model)as Frame;
 cbn[setLoc locals Nat.eqb heap]in Frame;exact Frame.
Qed.
End AguaLFrontSubRecordFrame.
Print Assumptions AguaLFrontSubRecordFrame.sub_field_normal.
