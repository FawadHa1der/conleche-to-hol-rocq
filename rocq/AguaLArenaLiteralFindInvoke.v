(** Complete source literal finder invocation: exact checked loop,
    caller restoration and finite collision-aware probe result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLMapState AguaLMapExec
  AguaLArenaStringReadCode AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralFindReady AguaLArenaLiteralFindFunction.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLMapState AguaLMapExec
  AguaLArenaStringReadCode AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralFindReady AguaLArenaLiteralFindFunction.
Unset Implicit Arguments.
Module AguaLArenaLiteralFindInvoke.
Local Opaque U W literalFindProbe.
Theorem literal_find_invoke p name matchName eqName fuel s tier o l hash values t :
  lookup p eqName=Some exactLimbsEq -> lookup p matchName=Some (exactLiteralMatch (W 0) eqName) ->
  lookup p name=Some (exactLiteralFind matchName) ->
  invoke p (exec p fuel) name [tier;o;l;hash] s=Ok (values,t) ->
  values=literalFindProbe (heap s) tier o l hash /\ t=s /\ values<>[].
Proof.
  intros Eq Match Lookup Run; apply invoke_body with (fd:=exactLiteralFind matchName) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]].
  destruct (map_exec_success p fuel literalFindVar (literalFindCanonical matchName)
    (State (heap s) (localsInit [tier;o;l;hash])) r last literal_find_var_injective Body)
    as [canonical [Body' Frame]].
  destruct fuel as [|fuel]; [discriminate|].
  destruct (literal_find_body p matchName eqName fuel (pullLocals literalFindVar (State (heap s) (localsInit [tier;o;l;hash])))
    r canonical Eq Match eq_refl Body') as [Signal [Memory Nonempty]].
  subst r; cbn [retVal] in Values; subst values; split; [reflexivity|split; [|exact Nonempty]].
  rewrite (proj1 Frame),Memory in Output; destruct s; exact Output.
Qed.
Print Assumptions literal_find_invoke.
End AguaLArenaLiteralFindInvoke.
