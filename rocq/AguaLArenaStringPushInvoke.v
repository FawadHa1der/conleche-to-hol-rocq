(** Complete successful string-name push calls preserve the full physical
    store and restore caller locals, including genuine growth executions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaNameGraphAppend AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringPushCode AguaLArenaStringPushBody.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaNameGraphAppend AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringPushCode AguaLArenaStringPushBody.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringPushInvoke.
Local Opaque U W.
Theorem string_push_persistent p name fuel s pre o l h j d dd values final persistent scratch :
  NameStringStore (heap s) false persistent scratch -> h=nameStringHash pre (namePoolBytes (heap s) o l) ->
  nameStringProbe (heap s) (W 0) pre o l=[W 0;W 0;j;d] ->
  lookup p name=Some completeStringPush -> invoke p (exec p fuel) name [W 0;pre;o;l;h;j] s=Ok (values,final) ->
  values=[count (constructorSchema CStr) (heap s) (W 0)] /\ locals final=locals s /\ NameStringStore (heap final) false
    (push nameStrEq persistent (pre,namePoolBytes (heap s) o l) dd (decode (makeHandle (constructorSchema CStr) (W 0) (count (constructorSchema CStr) (heap s) (W 0))))) scratch.
Proof.
  intros Rel Hash Probe Lookup Run; apply invoke_body with (fd:=completeStringPush) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (stringPushBody (mapS (lvF 7) (growCode 36 Fingerprint)))
    (State (heap s) (localsInit [W 0;pre;o;l;h;j]))=Ok (r,last)) in Body.
  destruct (string_push_body_persistent p fuel (State (heap s) (localsInit [W 0;pre;o;l;h;j])) r last
    persistent scratch d dd eq_refl Rel Hash Probe Body) as [Signal Store].
  subst r; cbn [retVal] in Values; split; [exact Values|]; subst final; split; [reflexivity|exact Store].
Qed.
Theorem string_push_scratch p name fuel s pre o l h j d dd values final on persistent scratch :
  NameStringStore (heap s) on persistent scratch -> h=nameStringHash pre (namePoolBytes (heap s) o l) ->
  nameStringProbe (heap s) (W 1) pre o l=[W 0;W 0;j;d] ->
  lookup p name=Some completeStringPush -> invoke p (exec p fuel) name [W 1;pre;o;l;h;j] s=Ok (values,final) ->
  values=[count (constructorSchema CStr) (heap s) (W 1)] /\ locals final=locals s /\ NameStringStore (heap final) on
    persistent (push nameStrEq scratch (pre,namePoolBytes (heap s) o l) dd (decode (makeHandle (constructorSchema CStr) (W 1) (count (constructorSchema CStr) (heap s) (W 1))))).
Proof.
  intros Rel Hash Probe Lookup Run; apply invoke_body with (fd:=completeStringPush) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (stringPushBody (mapS (lvF 7) (growCode 36 Fingerprint)))
    (State (heap s) (localsInit [W 1;pre;o;l;h;j]))=Ok (r,last)) in Body.
  destruct (string_push_body_scratch p fuel (State (heap s) (localsInit [W 1;pre;o;l;h;j])) r last
    on persistent scratch d dd eq_refl Rel Hash Probe Body) as [Signal Store].
  subst r; cbn [retVal] in Values; split; [exact Values|]; subst final; split; [reflexivity|exact Store].
Qed.
Print Assumptions string_push_persistent.
Print Assumptions string_push_scratch.
End AguaLArenaStringPushInvoke.
