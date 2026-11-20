(** Complete source let/projection finder invocation: exact checked loop,
    caller restoration and finite collision-aware probe result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLMapState AguaLMapExec
  AguaLArenaTripleFindCode AguaLArenaTripleFindReady AguaLArenaTripleFindFunction AguaLArenaTripleExprLayout.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLMapState AguaLMapExec
  AguaLArenaTripleFindCode AguaLArenaTripleFindReady AguaLArenaTripleFindFunction AguaLArenaTripleExprLayout.
Unset Implicit Arguments.
Module AguaLArenaTripleFindInvoke.
Local Opaque U W tripleMatch.
Local Opaque U W tripleFindProbe.
Theorem triple_find_invoke kind p name fuel s tier pre num third hash values t :
  lookup p name=Some (exactTripleFind kind) ->
  invoke p (exec p fuel) name [tier;pre;num;third;hash] s=Ok (values,t) ->
  values=(tripleFindProbe kind) (heap s) tier pre num third hash /\ t=s /\ values<>[].
Proof.
  intros Lookup Run; apply invoke_body with (fd:=(exactTripleFind kind)) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]].
  destruct (map_exec_success p fuel tripleFindVar (tripleFindCanonical kind)
    (State (heap s) (localsInit [tier;pre;num;third;hash])) r last triple_find_var_injective Body)
    as [canonical [Body' Frame]].
  destruct fuel as [|fuel]; [discriminate|].
  destruct (triple_find_body kind p fuel (pullLocals tripleFindVar (State (heap s) (localsInit [tier;pre;num;third;hash])))
    r canonical eq_refl Body') as [Signal [Memory Nonempty]].
  subst r; cbn [retVal] in Values; subst values; split; [reflexivity|split; [|exact Nonempty]].
  rewrite (proj1 Frame),Memory in Output; destruct s; exact Output.
Qed.
Print Assumptions triple_find_invoke.
End AguaLArenaTripleFindInvoke.
