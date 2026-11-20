(** Actual front_init preserves pool allocation and all existing string
    bounds while constructing its name/level stores through genuine calls. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceState AguaLFrontInitCode
  AguaLFrontIdEffects AguaLFrontIdPoolBounded AguaLFrontNullaryPool AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaNameLevelState AguaLArenaNameLevelCalls AguaLArenaNameStorePost
  AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaZeroStoresNamed AguaLArenaZeroFullPost
  AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState AguaLFrontInitCode
  AguaLFrontIdEffects AguaLFrontIdPoolBounded AguaLFrontNullaryPool AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaNameLevelState AguaLArenaNameLevelCalls AguaLArenaNameStorePost
  AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaZeroStoresNamed AguaLArenaZeroFullPost
  AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode.
Unset Implicit Arguments.
Module AguaLFrontInitPool.
Local Opaque U W.
Theorem front_init_body_pool names levels calls p fuel anonName anonFind anonPush anonGrowth
    zeroName zeroFind zeroPush zeroGrowth namePut levelPut s r final :
  NameLevelState names levels (heap s) -> PoolOK(heap s)->NamePoolBounded(heap s)->FrontIdClosed calls p -> calls namePut=true -> calls levelPut=true ->
  lookup p anonFind=Some (exactNullaryFind 34) ->
  lookup p anonPush=Some (exactNullaryPush 33 34 (W 34) anonGrowth) ->
  lookup p anonName=Some (exactNullaryIntern anonFind anonPush) ->
  lookup p zeroFind=Some (exactNullaryFind 9) ->
  lookup p zeroPush=Some (exactNullaryPush 8 9 (W 8) zeroGrowth) ->
  lookup p zeroName=Some (exactNullaryIntern zeroFind zeroPush) ->
  step p (exec p fuel) (frontInitBody anonName zeroName namePut levelPut) s=Ok(r,final) ->
  PoolOK(heap final)/\NamePoolBounded(heap final)/\r=Returned [W 0] /\ exists names' levels',NameViewsExtend names names' /\ LevelViewsExtend levels levels' /\
    NameLevelState names' levels' (heap final).
Proof.
  intros Initial Pool Bounded Closed NamePut LevelPut AF AP AN ZF ZP ZN Run.
  cbn [frontInitBody step evalArgs evalE bind] in Run.
  destruct (invoke p (exec p fuel) anonName [] s) as [[nvalues ns]|error] eqn:Anon;cbn [bind] in Run;[|discriminate].
  destruct(front_anon_pool names levels p fuel anonName anonFind anonPush anonGrowth s nvalues ns
    Initial Pool Bounded AF AP AN Anon)as[PoolAnon BoundedAnon].
  destruct (anon_shared_state levels names p fuel anonName anonFind anonPush anonGrowth s nvalues ns
    Initial AF AP AN Anon) as [_ [nameValue [NV [names' [NamesExtend [AfterAnon [NameD NameE]]]]]]].
  subst nvalues;cbn [setLocs setLoc locals Nat.eqb hd tl frontInitGuard step evalC frontInitBound evalE evalArgs evalCmp bind] in Run.
  destruct (U (W 4294967296) <=? U nameValue)%Z eqn:NameBound;cbn [step evalE bind locals setLoc Nat.eqb hd tl] in Run;[discriminate|].
  set (nameReady:=setLoc ns 0 nameValue) in *.
  destruct (invoke p (exec p fuel) namePut [W 0;nameValue] nameReady) as [[pvalues ps]|error] eqn:PutName;
    cbn [bind] in Run;[|discriminate].
  destruct (front_id_invoke_state calls p namePut fuel [W 0;nameValue] nameReady pvalues ps names' levels
    Closed NamePut AfterAnon PutName) as [_ AfterName].
  pose proof(proj2(front_id_invoke_frame calls p namePut fuel [W 0;nameValue] nameReady pvalues ps Closed NamePut PutName))as NameFrame.
  pose proof(front_id_pool_ok _ _ NameFrame PoolAnon)as PoolName.
  pose proof(front_id_pool_bounded _ _ NameFrame BoundedAnon)as BoundedName.
  set (zeroReady:=setLoc ps 1 (hd (W 0) pvalues)) in *.
  destruct (invoke p (exec p fuel) zeroName [] zeroReady) as [[zvalues zs]|error] eqn:Zero;
    cbn [bind] in Run;[|discriminate].
  destruct(front_zero_pool names' levels p fuel zeroName zeroFind zeroPush zeroGrowth zeroReady zvalues zs
    AfterName PoolName BoundedName ZF ZP ZN Zero)as[PoolZero BoundedZero].
  destruct AfterName as [Names Levels Built].
  destruct (zero_stores_named names' 0 levels p fuel zeroName zeroFind zeroPush zeroGrowth zeroReady zvalues zs
    Names Built Levels ZF ZP ZN Zero) as [_ [NamesAfter [zeroValue [ZV [levels' [LevelsExtend [BuiltAfter [LevelsAfter ZeroD]]]]]]]].
  subst zvalues;cbn [setLocs setLoc locals Nat.eqb hd tl frontInitGuard step evalC frontInitBound evalE evalArgs evalCmp bind] in Run.
  destruct (U (W 4294967296) <=? U zeroValue)%Z eqn:ZeroBound;cbn [step evalE bind locals setLoc Nat.eqb hd tl] in Run;[discriminate|].
  set (levelReady:=setLoc zs 0 zeroValue) in *.
  destruct (invoke p (exec p fuel) levelPut [W 0;zeroValue] levelReady) as [[lvalues ls]|error] eqn:PutLevel;
    cbn [bind] in Run;[|discriminate].
  assert (BeforeLevel:NameLevelState names' levels' (heap levelReady)) by (constructor;assumption).
  destruct (front_id_invoke_state calls p levelPut fuel [W 0;zeroValue] levelReady lvalues ls names' levels'
    Closed LevelPut BeforeLevel PutLevel) as [_ AfterLevel].
  pose proof(proj2(front_id_invoke_frame calls p levelPut fuel [W 0;zeroValue] levelReady lvalues ls Closed LevelPut PutLevel))as LevelFrame.
  pose proof(front_id_pool_ok _ _ LevelFrame PoolZero)as PoolFinal.
  pose proof(front_id_pool_bounded _ _ LevelFrame BoundedZero)as BoundedFinal.
  injection Run as Signal Output;subst r final;split;[exact PoolFinal|];split;[exact BoundedFinal|];split;[reflexivity|].
  exists names',levels';split;[exact NamesExtend|];split;[exact LevelsExtend|].
  exact AfterLevel.
Qed.
Theorem front_init_invoke_pool names levels calls p fuel name anonName anonFind anonPush anonGrowth
    zeroName zeroFind zeroPush zeroGrowth namePut levelPut s values final :
  NameLevelState names levels (heap s) -> PoolOK(heap s)->NamePoolBounded(heap s)->FrontIdClosed calls p -> calls namePut=true -> calls levelPut=true ->
  lookup p anonFind=Some (exactNullaryFind 34) ->
  lookup p anonPush=Some (exactNullaryPush 33 34 (W 34) anonGrowth) ->
  lookup p anonName=Some (exactNullaryIntern anonFind anonPush) ->
  lookup p zeroFind=Some (exactNullaryFind 9) ->
  lookup p zeroPush=Some (exactNullaryPush 8 9 (W 8) zeroGrowth) ->
  lookup p zeroName=Some (exactNullaryIntern zeroFind zeroPush) ->
  lookup p name=Some (exactFrontInit anonName zeroName namePut levelPut) ->
  invoke p (exec p fuel) name [] s=Ok(values,final) ->
  PoolOK(heap final)/\NamePoolBounded(heap final)/\values=[W 0] /\ locals final=locals s /\
    exists names' levels',NameViewsExtend names names' /\ LevelViewsExtend levels levels' /\
      NameLevelState names' levels' (heap final).
Proof.
  intros Initial Pool Bounded Closed NamePut LevelPut AF AP AN ZF ZP ZN Lookup Run.
  apply invoke_body with (fd:=exactFrontInit anonName zeroName namePut levelPut) in Run;[|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]];destruct fuel as [|fuel];[discriminate|].
  change (step p (exec p fuel) (frontInitBody anonName zeroName namePut levelPut)
    (State (heap s) (localsInit []))=Ok(r,last)) in Body.
  destruct (front_init_body_pool names levels calls p fuel anonName anonFind anonPush anonGrowth
    zeroName zeroFind zeroPush zeroGrowth namePut levelPut (State (heap s) (localsInit [])) r last
    Initial Pool Bounded Closed NamePut LevelPut AF AP AN ZF ZP ZN Body) as [PoolFinal[BoundedFinal[Signal Post]]].
  subst r final;cbn [retVal] in Values;split;[exact PoolFinal|];split;[exact BoundedFinal|];split;[exact Values|];split;[reflexivity|exact Post].
Qed.
Print Assumptions front_init_invoke_pool.
Print Assumptions front_init_body_pool.
End AguaLFrontInitPool.
