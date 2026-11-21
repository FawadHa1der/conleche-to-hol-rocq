(** Complete source literal finder invocation: exact checked loop,
    caller restoration and finite collision-aware probe result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLMapState AguaLMapExec
  AguaLArenaStringReadCode AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralKindFindReady AguaLArenaLiteralKindFindFunction.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLMapState AguaLMapExec
  AguaLArenaStringReadCode AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralKindFindReady AguaLArenaLiteralKindFindFunction.
Unset Implicit Arguments.
Module AguaLArenaLiteralKindFindInvoke.
Local Opaque U W literalKindFindProbe.
Theorem literal_kind_find_invoke kind p name matchName eqName fuel s tier o l hash values t :
  lookup p eqName=Some exactLimbsEq -> lookup p matchName=Some (exactLiteralMatch kind eqName) ->
  lookup p name=Some (exactLiteralFind matchName) ->
  invoke p (exec p fuel) name [tier;o;l;hash] s=Ok (values,t) ->
  values=literalKindFindProbe kind (heap s) tier o l hash /\ t=s /\ values<>[].
Proof.
  intros Eq Match Lookup Run; apply invoke_body with (fd:=exactLiteralFind matchName) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]].
  destruct (map_exec_success p fuel literalFindVar (literalFindCanonical matchName)
    (State (heap s) (localsInit [tier;o;l;hash])) r last literal_find_var_injective Body)
    as [canonical [Body' Frame]].
  destruct fuel as [|fuel]; [discriminate|].
  destruct (literal_kind_find_body kind p matchName eqName fuel (pullLocals literalFindVar (State (heap s) (localsInit [tier;o;l;hash])))
    r canonical Eq Match eq_refl Body') as [Signal [Memory Nonempty]].
  subst r; cbn [retVal] in Values; subst values; split; [reflexivity|split; [|exact Nonempty]].
  rewrite (proj1 Frame),Memory in Output; destruct s; exact Output.
Qed.
Print Assumptions literal_kind_find_invoke.
End AguaLArenaLiteralKindFindInvoke.
