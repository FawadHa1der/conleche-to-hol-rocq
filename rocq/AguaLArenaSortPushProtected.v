(** The actual sort push, including metadata and rehash, has a derived
    three-array footprint. The probe premise comes from its actual caller. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
 AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaLevelColumnPushInvoke AguaLArenaLevelColumnCallFrame
 AguaLArenaWordInternCode AguaLArenaExtraConstructorFrame.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
 AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaLevelColumnPushInvoke AguaLArenaLevelColumnCallFrame
 AguaLArenaWordInternCode AguaLArenaExtraConstructorFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSortPushProtected.
Local Opaque U W.
Theorem sort_push_call_protected p name fuel table state tier d r final:
 U tier<2->TierLayout(constructorSchema CSort)(heap state)tier->
 keyedProbe 17(heap state)tier(fnvWord(locals state 0))(locals state 0)=[W 0;W 0;locals state 5;d]->
 lookup p name=Some(completeLevelColumnPush(constructorSchema CSort)59 table)->
 step p(exec p fuel)(wordPushCall name tier)state=Ok(r,final)->
 r=Normal /\ ExtraConstructorFrame CSort 59(heap state)(heap final).
Proof.
 intros Tier Layout Probe Lookup;cbn[wordPushCall step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)name[tier;locals state 0;locals state 5]state)as[[values mid]|err]eqn:Call;cbn[bind];[|discriminate].
 destruct(level_column_call_frame p name fuel(constructorSchema CSort)59 table state tier(locals state 0)(locals state 5)d values mid
 (constructor_schema_wf CSort)eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Tier Layout Probe Lookup Call)as[Bound Frame].
 intro Run;injection Run as Signal Output;subst r final;split;[reflexivity|].
 eapply column_append_extra_frame;[discriminate|exact Tier|exact Frame].
Qed.
End AguaLArenaSortPushProtected.
Print Assumptions AguaLArenaSortPushProtected.sort_push_call_protected.
