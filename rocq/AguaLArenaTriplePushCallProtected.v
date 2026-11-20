(** Complete actual triple push caller frame follows its concrete append
    writes and original growth, preserving all unrelated constructor arrays. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaSlots
 AguaLArenaProtectedObservations AguaLArenaTripleExprLayout AguaLArenaTripleFindCode AguaLArenaTriplePushCode AguaLArenaTriplePushProtected.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaSlots
 AguaLArenaProtectedObservations AguaLArenaTripleExprLayout AguaLArenaTripleFindCode AguaLArenaTriplePushCode AguaLArenaTriplePushProtected.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTriplePushCallProtected.
Theorem triple_push_call_protected kind p fuel name s tier a b c j values final:
 U tier<2->TierLayout(constructorSchema(tripleExprConstructor kind))(heap s)tier->
 U j<U(slotCount(tripleSlotArray kind)(heap s)tier)->lookup p name=Some(completeTriplePush kind)->
 invoke p(exec p fuel)name[tier;a;b;c;j]s=Ok(values,final)->
 locals final=locals s /\ConstructorFrame(tripleExprConstructor kind)(heap s)(heap final).
Proof.
 intros Tier Layout Slot Lookup Run;pose proof(@invoke_locals p(exec p fuel)name[tier;a;b;c;j]s values final Run)as Locals.
 apply invoke_body with(fd:=completeTriplePush kind)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 pose proof(triple_push_protected kind p fuel(State(heap s)(localsInit[tier;a;b;c;j]))r last Tier Layout Slot Body)as Frame.
 split;[exact Locals|];subst final;exact Frame.
Qed.
End AguaLArenaTriplePushCallProtected.
Print Assumptions AguaLArenaTriplePushCallProtected.triple_push_call_protected.
