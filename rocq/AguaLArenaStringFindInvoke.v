(** Complete source string-name finder invocation: exact checked loop,
    caller restoration and finite collision-aware probe result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLMapState AguaLMapExec
  AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringFindReady AguaLArenaStringFindFunction.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLMapState AguaLMapExec
  AguaLArenaStringReadCode AguaLArenaStringFindCode AguaLArenaStringFindReady AguaLArenaStringFindFunction.
Unset Implicit Arguments.
Module AguaLArenaStringFindInvoke.
Local Opaque U W stringFindProbe.
Theorem string_find_invoke p name matchName eqName fuel s tier pre o l hash values t :
  lookup p eqName=Some exactLimbsEq -> lookup p matchName=Some (exactNameStringMatch eqName) ->
  lookup p name=Some (exactStringFind matchName) ->
  invoke p (exec p fuel) name [tier;pre;o;l;hash] s=Ok (values,t) ->
  values=stringFindProbe (heap s) tier pre o l hash /\ t=s /\ values<>[].
Proof.
  intros Eq Match Lookup Run; apply invoke_body with (fd:=exactStringFind matchName) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]].
  destruct (map_exec_success p fuel stringFindVar (stringFindCanonical matchName)
    (State (heap s) (localsInit [tier;pre;o;l;hash])) r last string_find_var_injective Body)
    as [canonical [Body' Frame]].
  destruct fuel as [|fuel]; [discriminate|].
  destruct (string_find_body p matchName eqName fuel (pullLocals stringFindVar (State (heap s) (localsInit [tier;pre;o;l;hash])))
    r canonical Eq Match eq_refl Body') as [Signal [Memory Nonempty]].
  subst r; cbn [retVal] in Values; subst values; split; [reflexivity|split; [|exact Nonempty]].
  rewrite (proj1 Frame),Memory in Output; destruct s; exact Output.
Qed.
Print Assumptions string_find_invoke.
End AguaLArenaStringFindInvoke.
