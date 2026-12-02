(** The literal definition-tag guard in hoist_targets_go selects the actual
    recognition/call arm and retains the loop's five input locals. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet AguaLHoistOperationRecognize.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet AguaLHoistOperationRecognize.
Unset Implicit Arguments.
Module AguaLHoistOperationArm.
Definition body recordName depsName walkName:=
 Ite(Compare Eq(Ld64 67(Var 5))(Const(W 2)))(AguaLHoistOperationRecognize.body recordName depsName walkName)Skip.
Inductive Action p recordName depsName walkName index order target stack row:mem->mem->Prop:=
 |skip m:eqb(readWord m(tier0 67)row)(W 2)=false->
  Action p recordName depsName walkName index order target stack row m m
 |take before after:eqb(readWord before(tier0 67)row)(W 2)=true->
  Recognized p recordName depsName walkName index order target stack row before after->
  Action p recordName depsName walkName index order target stack row before after.
Local Opaque U W readWord eqb AguaLHoistOperationRecognize.body.
Theorem execution p fuel recordName depsName walkName s signal final:
 step p(exec p fuel)(body recordName depsName walkName)s=Ok(signal,final)->
 signal=Normal/\Action p recordName depsName walkName(locals s 4)(locals s 0)(locals s 2)(locals s 3)
   (locals s 5)(heap s)(heap final)/\
 (forall slot,(slot<6)%nat->locals final slot=locals s slot).
Proof.
 intro Run;cbn[body step evalC evalE evalCmp bind]in Run.
 destruct(ld64(heap s)(tier0 67)(locals s 5))as[tag|error]eqn:Read;cbn[bind]in Run;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ Read)as Tag.
 destruct(eqb tag(W 2))eqn:Guard;cbn[step]in Run.
 - destruct(AguaLHoistOperationRecognize.execution p fuel recordName depsName walkName s signal final Run)
    as[Signal[Recognized Locals]].
   split;[exact Signal|split].
   + apply take;[rewrite Tag;exact Guard|exact Recognized].
   + intros slot Small;apply Locals;lia.
 - injection Run as Signal Final;subst signal final;split;[reflexivity|split].
   + apply skip;rewrite Tag;exact Guard.
   + intros;reflexivity.
Qed.
End AguaLHoistOperationArm.
Print Assumptions AguaLHoistOperationArm.execution.
