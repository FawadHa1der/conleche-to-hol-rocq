(** The real end-of-field update marks the seen bit, advances to the parsed
    value endpoint and requires a comma before another field. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontReadNatCode
 AguaLFrontSubRecordCode AguaLFrontSubSlotsExecution AguaLFrontSubSlotsFrame.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontReadNatCode
 AguaLFrontSubRecordCode AguaLFrontSubSlotsExecution AguaLFrontSubSlotsFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubRecordSave.
Definition subSaveState s:=setLoc(setLoc(setLoc s 5(evalBin BOr(locals s 5%nat)(locals s 16%nat)))3(locals s 14%nat))4(W 0).
Definition subSaveModel fuel s:=option_map subSaveState(subSlotsModel fuel s).
Theorem sub_record_save p fuel name s q t:lookup p name=Some exactReadNat ->
 step p(exec p fuel)(subRecordSave name)s=Ok(q,t) ->q=Normal /\ subSaveModel fuel s=Some t.
Proof.
 intros Name Run;unfold subRecordSave in Run;cbn[step]in Run.
 destruct(step p(exec p fuel)(subSlots name)s)as[[r slots]|error]eqn:Slots;cbn[bind]in Run;[|discriminate].
 destruct(sub_slots_execution p fuel name s r slots Name Slots)as[Normal Model];subst r.
 cbn[step evalE bind setLoc locals Nat.eqb]in Run;inversion Run;subst;split;[reflexivity|].
 unfold subSaveModel;rewrite Model;reflexivity.
Qed.
Theorem sub_save_heap fuel s t:subSaveModel fuel s=Some t ->heap t=heap s.
Proof.
 unfold subSaveModel;destruct(subSlotsModel fuel s)as[slots|]eqn:Slots;cbn[option_map];intro Model;[|discriminate].
 inversion Model;subst;cbn[subSaveState setLoc heap];exact(proj1(sub_slots_frame fuel s slots Slots)).
Qed.
Theorem sub_save_control fuel s t:subSaveModel fuel s=Some t ->
 locals t 3%nat=locals s 14%nat /\ locals t 4%nat=W 0 /\
 locals t 5%nat=evalBin BOr(locals s 5%nat)(locals s 16%nat).
Proof.
 unfold subSaveModel;destruct(subSlotsModel fuel s)as[slots|]eqn:Slots;cbn[option_map];intro Model;[|discriminate].
 inversion Model;subst;cbn[subSaveState setLoc locals Nat.eqb].
 destruct(sub_slots_frame fuel s slots Slots)as[Memory Frame].
 rewrite(Frame 14%nat),(Frame 5%nat),(Frame 16%nat);try(repeat split;discriminate);repeat split;reflexivity.
Qed.
End AguaLFrontSubRecordSave.
Print Assumptions AguaLFrontSubRecordSave.sub_record_save.
