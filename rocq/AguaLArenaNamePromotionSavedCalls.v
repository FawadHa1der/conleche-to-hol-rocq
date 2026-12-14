(** F7 source candidate: normalize the derived parent/interner events.
    Local payload preservation follows actual invoke restoration and the
    explicit assignment destinations. No pool/heap preservation is claimed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaNamePromotionReaderExpr
 AguaLArenaNamePromotionControl AguaLArenaNamePromotionArmTrace AguaLArenaNamePromotionOuterTrace
 AguaLArenaNamePromotionPutTrace.
Import ListNotations X64Words AguaL AguaLArenaNamePromotionReaderExpr
 AguaLArenaNamePromotionControl AguaLArenaNamePromotionArmTrace AguaLArenaNamePromotionOuterTrace
 AguaLArenaNamePromotionPutTrace.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionSavedCalls.

Theorem pn_second_probe_saved_call p fuel s value final : PNOuterMiss p fuel s value final ->
 exists armValues armMiddle probeValues probeMiddle putValues putMiddle,
 let armed:=setLocs armMiddle[5%nat]armValues in
 let probed:=setLocs probeMiddle[2%nat;3%nat;4%nat]probeValues in
 invoke p(exec p fuel)"pn_arm"[sub(locals s 0)(W 1);locals s 1]s=Ok(armValues,armMiddle) /\
 invoke p(exec p fuel)"pn_find"[locals s 1;W 0]armed=Ok(probeValues,probeMiddle) /\
 invoke p(exec p fuel)"pn_put"
  [locals s 1;W 0;hd(W 0)armValues;hd(W 0)probeValues;hd(W 0)(tl probeValues)]
  probed=Ok(putValues,putMiddle) /\
 PNPutPath p fuel probed(locals s 1)(hd(W 0)armValues)(hd(W 0)probeValues)
  (hd(W 0)(tl probeValues))putValues putMiddle /\
 value=hd(W 0)armValues /\ final=setLocs putMiddle[6%nat]putValues.
Proof.
 intro Path;pose proof(pn_outer_miss_saved p fuel s value final Path)as[Fuel[Handle Result]].
 destruct Path as[armValues[armMiddle[probeValues[probeMiddle[putValues[putMiddle
  [Arm[Probe[Put[Route[Value Final]]]]]]]]]]].
 exists armValues,armMiddle,probeValues,probeMiddle,putValues,putMiddle;cbn zeta.
 pose proof(pn_call_saved_local _ _ _ _ _ _ _ _ _ 1 Arm ltac:(cbn;intuition discriminate))as ArmHandle.
 pose proof(pn_call_assigned_one _ _ _ _ _ _ _ _ _ Arm)as ArmResult.
 pose proof(pn_call_saved_local _ _ _ _ _ _ _ _ _ 1 Probe ltac:(cbn;intuition discriminate))as ProbeHandle.
 pose proof(pn_call_saved_local _ _ _ _ _ _ _ _ _ 5 Probe ltac:(cbn;intuition discriminate))as ProbeResult.
 pose proof(pn_call_assigned_probe _ _ _ _ _ _ Probe)as[Found[Slot Steps]].
 pose proof(pn_call_saved_local _ _ _ _ _ _ _ _ _ 5 Put ltac:(cbn;intuition discriminate))as PutResult.
 pose proof(proj1 Probe)as ProbeRun;rewrite ArmHandle in ProbeRun.
 pose proof(proj1 Put)as PutRun;rewrite ProbeHandle,ArmHandle,ProbeResult,ArmResult,Found,Slot in PutRun.
 rewrite ProbeHandle,ArmHandle,ProbeResult,ArmResult,Found,Slot in Route.
 split;[exact(proj1 Arm)|split;[exact ProbeRun|split;[exact PutRun|split;[exact Route|]]]].
 split;[rewrite Value,PutResult,ProbeResult;exact ArmResult|exact Final].
Qed.

Theorem pn_string_saved_calls p fuel s value final : PNStringPath p fuel s value final ->
 exists parent offset length childValues childMiddle internValues internMiddle,
 let saved:=setLoc(setLoc(setLoc s 5 parent)6 offset)7 length in
 let promoted:=setLocs childMiddle[5%nat]childValues in
 evalE pnArmStringParent s=Ok parent /\ evalE pnArmStringOffset s=Ok offset /\
 evalE pnArmStringLength s=Ok length /\
 invoke p(exec p fuel)"promote_n"[locals s 0;parent]saved=Ok(childValues,childMiddle) /\
 locals childMiddle=locals saved /\
 locals promoted 0=locals s 0 /\ locals promoted 6=offset /\ locals promoted 7=length /\
 invoke p(exec p fuel)"pi_nstr"[hd(W 0)childValues;offset;length]promoted=Ok(internValues,internMiddle) /\
 value=hd(W 0)internValues /\ final=setLocs internMiddle[8%nat]internValues.
Proof.
 intros[Count[parent[offset[length[childValues[childMiddle[internValues[internMiddle
  [Parent[Offset[Length[Child[Intern[Value Final]]]]]]]]]]]]]].
 exists parent,offset,length,childValues,childMiddle,internValues,internMiddle;cbn zeta.
 assert(ReadOffset:evalE pnArmStringOffset s=Ok offset)by exact Offset.
 assert(ReadLength:evalE pnArmStringLength s=Ok length)by exact Length.
 pose proof(pn_call_saved_local _ _ _ _ _ _ _ _ _ 0 Child ltac:(cbn;intuition discriminate))as Fuel.
 pose proof(pn_call_saved_local _ _ _ _ _ _ _ _ _ 6 Child ltac:(cbn;intuition discriminate))as SavedOffset.
 pose proof(pn_call_saved_local _ _ _ _ _ _ _ _ _ 7 Child ltac:(cbn;intuition discriminate))as SavedLength.
 pose proof(pn_call_assigned_one _ _ _ _ _ _ _ _ _ Child)as Promoted.
 pose proof(proj1 Intern)as Call;rewrite Promoted,SavedOffset,SavedLength in Call.
 split;[exact Parent|split;[exact ReadOffset|split;[exact ReadLength|]]].
 split;[exact(proj1 Child)|split;[exact(proj1(proj2 Child))|]].
 split;[exact Fuel|split;[exact SavedOffset|split;[exact SavedLength|]]].
 split;[exact Call|split;[rewrite Value;exact(pn_call_assigned_one _ _ _ _ _ _ _ _ _ Intern)|exact Final]].
Qed.

Theorem pn_number_saved_calls p fuel s value final : PNNumberPath p fuel s value final ->
 exists parent number childValues childMiddle internValues internMiddle,
 let saved:=setLoc(setLoc s 5 parent)6 number in
 let promoted:=setLocs childMiddle[5%nat]childValues in
 evalE pnArmNumberParent s=Ok parent /\ evalE pnArmNumberValue s=Ok number /\
 invoke p(exec p fuel)"promote_n"[locals s 0;parent]saved=Ok(childValues,childMiddle) /\
 locals childMiddle=locals saved /\ locals promoted 0=locals s 0 /\ locals promoted 6=number /\
 invoke p(exec p fuel)"pi_nnum"[hd(W 0)childValues;number]promoted=Ok(internValues,internMiddle) /\
 value=hd(W 0)internValues /\ final=setLocs internMiddle[8%nat]internValues.
Proof.
 intros[Count[parent[number[childValues[childMiddle[internValues[internMiddle
  [Parent[Number[Child[Intern[Value Final]]]]]]]]]]]].
 exists parent,number,childValues,childMiddle,internValues,internMiddle;cbn zeta.
 assert(ReadNumber:evalE pnArmNumberValue s=Ok number)by exact Number.
 pose proof(pn_call_saved_local _ _ _ _ _ _ _ _ _ 0 Child ltac:(cbn;intuition discriminate))as Fuel.
 pose proof(pn_call_saved_local _ _ _ _ _ _ _ _ _ 6 Child ltac:(cbn;intuition discriminate))as SavedNumber.
 pose proof(pn_call_assigned_one _ _ _ _ _ _ _ _ _ Child)as Promoted.
 pose proof(proj1 Intern)as Call;rewrite Promoted,SavedNumber in Call.
 split;[exact Parent|split;[exact ReadNumber|]].
 split;[exact(proj1 Child)|split;[exact(proj1(proj2 Child))|]].
 split;[exact Fuel|split;[exact SavedNumber|]].
 split;[exact Call|split;[rewrite Value;exact(pn_call_assigned_one _ _ _ _ _ _ _ _ _ Intern)|exact Final]].
Qed.

(** The anonymous path contains no parent invocation and places no guard on
    local0. This specialization has source word fuel zero, not interpreter
    fuel zero; it asserts only the observed successful run. *)
Theorem pn_anon_zero_remaining p fuel s signal final : locals s 0=W 0 ->
 step p(exec p fuel)pnAnonBody s=Ok(signal,final) ->
 exists value,signal=Returned[value] /\ PNAnonPath p fuel s value final.
Proof. intros SourceZero Run;exact(pn_anon_body_step p fuel s signal final Run). Qed.

End AguaLArenaNamePromotionSavedCalls.
Print Assumptions AguaLArenaNamePromotionSavedCalls.pn_second_probe_saved_call.
Print Assumptions AguaLArenaNamePromotionSavedCalls.pn_string_saved_calls.
Print Assumptions AguaLArenaNamePromotionSavedCalls.pn_number_saved_calls.
Print Assumptions AguaLArenaNamePromotionSavedCalls.pn_anon_zero_remaining.
