(** Complete original string-push calls retain the live pool range invariant,
    including any hash-table growth following the actual record writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLArenaSchema AguaLArenaSchemaArrays AguaLArenaSchemas
  AguaLArenaRelation AguaLArenaAppendContracts AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaNameStringRelation AguaLArenaStringPushCode AguaLArenaStringPushPrefix AguaLArenaStringCallFrame
  AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaStringAppendPool AguaLArenaStringPoolMetadata.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLArenaSchema AguaLArenaSchemaArrays AguaLArenaSchemas
  AguaLArenaRelation AguaLArenaAppendContracts AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaNameStringRelation AguaLArenaStringPushCode AguaLArenaStringPushPrefix AguaLArenaStringCallFrame
  AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaStringAppendPool AguaLArenaStringPoolMetadata.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringCallPool.
Local Opaque word byte U W.
Theorem string_call_room p name fuel s tier pre o l h j values final :
  lookup p name=Some completeStringPush ->
  invoke p(exec p fuel)name[tier;pre;o;l;h;j]s=Ok(values,final) -> PushRoom(constructorSchema CStr)(heap s)tier.
Proof.
  intros Lookup Run;apply invoke_body with(fd:=completeStringPush)in Run;[|exact Lookup].
  destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
  change(step p(exec p fuel)(stringPushBody(mapS(lvF 7)(growCode 36 Fingerprint)))
    (State(heap s)(localsInit[tier;pre;o;l;h;j]))=Ok(r,last))in Body.
  unfold stringPushBody in Body.
  destruct(string_push_prefix p(exec p fuel)_(State(heap s)(localsInit[tier;pre;o;l;h;j]))r last Body)
    as[mid[Memory[T[Index[Room Tail]]]]];exact Room.
Qed.
Theorem string_call_pool_bounded p name fuel s tier pre o l h j d values final on persistent scratch :
  U tier<2 -> NameStringStore(heap s)on persistent scratch -> NamePoolBounded(heap s) ->
  U o+U l<=U(poolTop(heap s)) ->
  nameStringProbe(heap s)tier pre o l=[W 0;W 0;j;d] -> lookup p name=Some completeStringPush ->
  invoke p(exec p fuel)name[tier;pre;o;l;h;j]s=Ok(values,final) -> NamePoolBounded(heap final).
Proof.
  intros Tier Store Bounds Fresh Probe Lookup Run.
  pose proof Store as[_[_[_[_[Low High]]]]].
  assert(Layout:TierLayout(constructorSchema CStr)(heap s)tier).
  { destruct(tier_small_cases tier Tier)as[T|T];subst tier;assumption. }
  destruct(string_call_frame p name fuel s tier pre o l h j d values final Tier Layout Probe Lookup Run)as[Small Frame].
  apply name_pool_bounded_arrays with(before:=AguaLArenaAppend.AguaLArenaAppend.appendRecord(constructorSchema CStr)
    (heap s)tier[pre;o;l;h]j(count(constructorSchema CStr)(heap s)tier)h).
  - apply Frame;discriminate.
  - intro t;apply Frame;discriminate.
  - apply string_append_pool_bounded;try assumption.
    + eapply string_call_room;eassumption.
    + exact(string_store_control_bound _ _ _ _ Store tier Tier).
    + exact(string_store_count_bound _ _ _ _ Store).
Qed.
Print Assumptions string_call_pool_bounded.
End AguaLArenaStringCallPool.
