(** Numeric-name push calls preserve all non-slot arrays exactly as append,
    with the incoming insertion-slot bound derived from actual probing. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaRelation AguaLArenaAppend AguaLArenaStoreProbe AguaLArenaStoreProbeFree AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaNameNumberRelation AguaLArenaNumberPushCode AguaLArenaNumberPushFrame.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaRelation AguaLArenaAppend AguaLArenaStoreProbe AguaLArenaStoreProbeFree AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaNameNumberRelation AguaLArenaNumberPushCode AguaLArenaNumberPushFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberCallFrame.
Local Opaque U W fnvPair.
Theorem number_call_frame p name fuel s tier pre num j d values final :
  U tier<2 -> TierLayout (constructorSchema CNum) (heap s) tier ->
  nameNumberProbe (heap s) tier pre num=[W 0;W 0;j;d] ->
  lookup p name=Some completeNumberPush -> invoke p (exec p fuel) name [tier;pre;num;j] s=Ok (values,final) ->
  U (count (constructorSchema CNum) (heap s) tier)<67108864 /\
  forall a,arr a<>38%nat -> words (heap final) a=words
    (appendRecord (constructorSchema CNum) (heap s) tier [pre;num] j (count (constructorSchema CNum) (heap s) tier) (fnvPair pre num)) a.
Proof.
  intros Tier Layout Probe Lookup Run.
  destruct (store_probe_free_slot (constructorSchema CNum) (heap s) tier (nameNumberMatch (heap s) tier pre num)
    false (fnvPair pre num) (fnvPair pre num) j d Layout Probe) as [Slot Free].
  apply invoke_body with (fd:=completeNumberPush) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (numberPushBody (mapS (lvF 5) (growCode 38 Fingerprint)))
    (State (heap s) (localsInit [tier;pre;num;j]))=Ok (r,last)) in Body.
  pose proof (number_push_frame p fuel (State (heap s) (localsInit [tier;pre;num;j])) r last Tier Layout Slot Body) as Frame.
  subst final; exact Frame.
Qed.
Print Assumptions number_call_frame.
End AguaLArenaNumberCallFrame.
