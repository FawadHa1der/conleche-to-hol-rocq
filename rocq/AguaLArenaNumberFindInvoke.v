(** Complete source numeric-name finder invocation: exact checked loop,
    caller restoration and finite collision-aware probe result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLMapState AguaLMapExec
  AguaLArenaNumberFindCode AguaLArenaNumberFindReady AguaLArenaNumberFindFunction.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLMapState AguaLMapExec
  AguaLArenaNumberFindCode AguaLArenaNumberFindReady AguaLArenaNumberFindFunction.
Unset Implicit Arguments.
Module AguaLArenaNumberFindInvoke.
Local Opaque U W numberFindProbe.
Theorem number_find_invoke p name fuel s tier pre num hash values t :
  lookup p name=Some exactNumberFind ->
  invoke p (exec p fuel) name [tier;pre;num;hash] s=Ok (values,t) ->
  values=numberFindProbe (heap s) tier pre num hash /\ t=s /\ values<>[].
Proof.
  intros Lookup Run; apply invoke_body with (fd:=exactNumberFind) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]].
  destruct (map_exec_success p fuel numberFindVar numberFindCanonical
    (State (heap s) (localsInit [tier;pre;num;hash])) r last number_find_var_injective Body)
    as [canonical [Body' Frame]].
  destruct fuel as [|fuel]; [discriminate|].
  destruct (number_find_body p fuel (pullLocals numberFindVar (State (heap s) (localsInit [tier;pre;num;hash])))
    r canonical eq_refl Body') as [Signal [Memory Nonempty]].
  subst r; cbn [retVal] in Values; subst values; split; [reflexivity|split; [|exact Nonempty]].
  rewrite (proj1 Frame),Memory in Output; destruct s; exact Output.
Qed.
Print Assumptions number_find_invoke.
End AguaLArenaNumberFindInvoke.
