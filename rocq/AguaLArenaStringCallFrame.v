(** Numeric-name push calls preserve all non-slot arrays exactly as append,
    with the incoming insertion-slot bound derived from actual probing. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaRelation AguaLArenaAppend AguaLArenaStoreProbe AguaLArenaStoreProbeFree AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaNameStringHash AguaLArenaNamePoolBytes AguaLArenaNameStringMatch AguaLArenaNameStringRelation AguaLArenaStringPushCode AguaLArenaStringPushFrame.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaRelation AguaLArenaAppend AguaLArenaStoreProbe AguaLArenaStoreProbeFree AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaNameStringHash AguaLArenaNamePoolBytes AguaLArenaNameStringMatch AguaLArenaNameStringRelation AguaLArenaStringPushCode AguaLArenaStringPushFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringCallFrame.
Local Opaque U W fnvPair.
Theorem string_call_frame p name fuel s tier pre o l h j d values final :
  U tier<2 -> TierLayout (constructorSchema CStr) (heap s) tier ->
  nameStringProbe (heap s) tier pre o l=[W 0;W 0;j;d] ->
  lookup p name=Some completeStringPush -> invoke p (exec p fuel) name [tier;pre;o;l;h;j] s=Ok (values,final) ->
  U (count (constructorSchema CStr) (heap s) tier)<67108864 /\
  forall a,arr a<>36%nat -> words (heap final) a=words
    (appendRecord (constructorSchema CStr) (heap s) tier [pre;o;l;h] j (count (constructorSchema CStr) (heap s) tier) h) a.
Proof.
  intros Tier Layout Probe Lookup Run.
  destruct (store_probe_free_slot (constructorSchema CStr) (heap s) tier (fun i=>nameStringMatchValue (heap s) tier i pre o l (nameStringHash pre (namePoolBytes (heap s) o l)))
    false (nameStringHash pre (namePoolBytes (heap s) o l)) (nameStringHash pre (namePoolBytes (heap s) o l)) j d Layout Probe) as [Slot Free].
  apply invoke_body with (fd:=completeStringPush) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (stringPushBody (mapS (lvF 7) (growCode 36 Fingerprint)))
    (State (heap s) (localsInit [tier;pre;o;l;h;j]))=Ok (r,last)) in Body.
  pose proof (string_push_frame p fuel (State (heap s) (localsInit [tier;pre;o;l;h;j])) r last Tier Layout Slot Body) as Frame.
  subst final; exact Frame.
Qed.
Print Assumptions string_call_frame.
End AguaLArenaStringCallFrame.
