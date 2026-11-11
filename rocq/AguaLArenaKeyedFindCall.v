(** Actual renamed exact-table function calls, including caller restoration,
    refine the finite word probe for their packed key and supplied hash. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaFindRenaming
  AguaLArenaKeyedProbe AguaLArenaKeyedFindBody.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaFindRenaming
  AguaLArenaKeyedProbe AguaLArenaKeyedFindBody.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaKeyedFindCall.
Definition exactKeyWord keys := match keys with
| []=>W 0 | [key]=>key | first::second::_=>evalBin BOr first (evalBin BShl second (W 32)) end.
Lemma keyed_argument_hash keys tier hash : localsInit (tier::keys++[hash]) (lvF (List.length keys) 1)=hash.
Proof.
  unfold localsInit,lvF; cbn [Nat.eqb Nat.add nth]; induction keys; cbn; [reflexivity|exact IHkeys].
Qed.
Lemma keyed_argument_counter keys tier hash : localsInit (tier::keys++[hash]) (lvF (List.length keys) 4)=W 0.
Proof.
  unfold localsInit; apply nth_overflow; unfold lvF; cbn [Nat.eqb List.length]; rewrite app_length; cbn; lia.
Qed.
Lemma keyed_argument_query keys tier hash m : exactQueryValue (List.length keys) (State m (localsInit (tier::keys++[hash])))=exactKeyWord keys.
Proof. destruct keys as [|first [|second rest]]; reflexivity. Qed.
Local Opaque U W keyedProbe.
Theorem keyed_find_invoke p name sa nk fuel s tier keys hash values t : List.length keys=nk ->
  lookup p name=Some (exactKeyedFind sa nk) ->
  invoke p (exec p fuel) name (tier::keys++[hash]) s=Ok (values,t) ->
  values=keyedProbe sa (heap s) tier hash (exactKeyWord keys) /\ t=s /\ values<>[].
Proof.
  intros Length Lookup Run; subst nk; apply invoke_body with (fd:=exactKeyedFind sa (List.length keys)) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (keyedFindBody sa (List.length keys))
    (State (heap s) (localsInit (tier::keys++[hash])))=Ok (r,last)) in Body.
  destruct (keyed_find_body p fuel sa (List.length keys) (State (heap s) (localsInit (tier::keys++[hash]))) r last
    (keyed_argument_counter keys tier hash) Body) as [Signal [Memory Nonempty]].
  cbn [locals heap] in Signal,Nonempty; rewrite keyed_argument_hash,keyed_argument_query in Signal,Nonempty.
  subst r; cbn [retVal] in Values; subst values; split; [reflexivity|split; [|exact Nonempty]].
  rewrite Memory in Output; destruct s; exact Output.
Qed.
Print Assumptions keyed_find_invoke.
End AguaLArenaKeyedFindCall.
