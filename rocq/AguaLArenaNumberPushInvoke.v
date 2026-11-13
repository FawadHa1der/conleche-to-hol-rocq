(** Complete successful numeric-name push calls preserve the full physical
    store and restore caller locals, including genuine growth executions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaNameNumberRelation AguaLArenaNumberPushCode AguaLArenaNumberPushBody.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaNameNumberRelation AguaLArenaNumberPushCode AguaLArenaNumberPushBody.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberPushInvoke.
Local Opaque U W.
Theorem number_push_persistent p name fuel s pre num j d dd values final persistent scratch :
  NameNumberStore (heap s) false persistent scratch -> nameNumberProbe (heap s) (W 0) pre num=[W 0;W 0;j;d] ->
  lookup p name=Some completeNumberPush -> invoke p (exec p fuel) name [W 0;pre;num;j] s=Ok (values,final) ->
  values=[count (constructorSchema CNum) (heap s) (W 0)] /\ locals final=locals s /\ NameNumberStore (heap final) false
    (push pairEq persistent (pre,num) dd (decode (makeHandle (constructorSchema CNum) (W 0) (count (constructorSchema CNum) (heap s) (W 0))))) scratch.
Proof.
  intros Rel Probe Lookup Run; apply invoke_body with (fd:=completeNumberPush) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (numberPushBody (mapS (lvF 5) (growCode 38 Fingerprint)))
    (State (heap s) (localsInit [W 0;pre;num;j]))=Ok (r,last)) in Body.
  destruct (number_push_body_persistent p fuel (State (heap s) (localsInit [W 0;pre;num;j])) r last
    persistent scratch d dd eq_refl Rel Probe Body) as [Signal Store].
  subst r; cbn [retVal] in Values; split; [exact Values|]; subst final; split; [reflexivity|exact Store].
Qed.
Theorem number_push_scratch p name fuel s pre num j d dd values final on persistent scratch :
  NameNumberStore (heap s) on persistent scratch -> nameNumberProbe (heap s) (W 1) pre num=[W 0;W 0;j;d] ->
  lookup p name=Some completeNumberPush -> invoke p (exec p fuel) name [W 1;pre;num;j] s=Ok (values,final) ->
  values=[count (constructorSchema CNum) (heap s) (W 1)] /\ locals final=locals s /\ NameNumberStore (heap final) on
    persistent (push pairEq scratch (pre,num) dd (decode (makeHandle (constructorSchema CNum) (W 1) (count (constructorSchema CNum) (heap s) (W 1))))).
Proof.
  intros Rel Probe Lookup Run; apply invoke_body with (fd:=completeNumberPush) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (numberPushBody (mapS (lvF 5) (growCode 38 Fingerprint)))
    (State (heap s) (localsInit [W 1;pre;num;j]))=Ok (r,last)) in Body.
  destruct (number_push_body_scratch p fuel (State (heap s) (localsInit [W 1;pre;num;j])) r last
    on persistent scratch d dd eq_refl Rel Probe Body) as [Signal Store].
  subst r; cbn [retVal] in Values; split; [exact Values|]; subst final; split; [reflexivity|exact Store].
Qed.
Print Assumptions number_push_persistent.
Print Assumptions number_push_scratch.
End AguaLArenaNumberPushInvoke.
