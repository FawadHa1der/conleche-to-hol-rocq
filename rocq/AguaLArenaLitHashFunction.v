(** Complete original lit_hash function returns its finite FNV fold of the
    actual pool and preserves all memory and caller locals on success. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaPoolHash
  AguaLArenaPoolResolve AguaLArenaStringReadCode AguaLArenaLitHashStep AguaLArenaLitHashLoop.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaPoolHash
  AguaLArenaPoolResolve AguaLArenaStringReadCode AguaLArenaLitHashStep AguaLArenaLitHashLoop.
Unset Implicit Arguments.
Module AguaLArenaLitHashFunction.
Local Opaque U W.
Theorem lit_hash_function p fuel s r final : locals s 2=W 0 ->
  exec p fuel (body exactLitHash) s=Ok (r,final) -> heap final=heap s /\
  r=Returned [poolHash (heap s) (locals s 0) (locals s 1)].
Proof.
  intros Start; destruct fuel as [|fuel]; [discriminate|]; cbn [exec exactLitHash body step evalE bind].
  set (seed:=setLoc s 3 fnvSeed).
  destruct (step p (exec p fuel) (sliceResolve 0 1 4 5) seed) as [[ra a]|error] eqn:A; cbn [bind]; [|discriminate].
  destruct (slice_resolve_success p (exec p fuel) 0 1 4 5 seed ra a ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) A)
    as [RA [SA Bound]]; subst ra a; cbn [bind].
  set (a:=sliceResolveState seed 0 4 5).
  assert (Resolved:HashResolved a) by (repeat split; try reflexivity; exact Bound).
  destruct (step p (exec p fuel) litHashLoop a) as [[signal mid]|error] eqn:Loop; cbn [bind]; [|discriminate].
  destruct (lit_hash_loop p (Datatypes.S fuel) a signal mid Resolved Loop) as [Memory [Signal Value]].
  subst signal; cbn [step evalArgs evalE bind]; intro Run; injection Run as Signal State; subst r final.
  split; [exact Memory|].
  change (locals mid 3=poolHashFrom (heap s) (locals s 0) (locals s 1) (locals s 2) fnvSeed) in Value.
  rewrite Start in Value; rewrite Value; reflexivity.
Qed.
Theorem lit_hash_invoke p name fuel s o l values final : lookup p name=Some exactLitHash ->
  invoke p (exec p fuel) name [o;l] s=Ok (values,final) ->
  values=[poolHash (heap s) o l] /\ final=s.
Proof.
  intros Lookup Run; apply invoke_body with (fd:=exactLitHash) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]].
  destruct (lit_hash_function p fuel (State (heap s) (localsInit [o;l])) r last eq_refl Body) as [Memory Signal].
  subst r; cbn [retVal] in Values; split; [exact Values|].
  subst final; rewrite Memory; destruct s; reflexivity.
Qed.
Print Assumptions lit_hash_function.
Print Assumptions lit_hash_invoke.
End AguaLArenaLitHashFunction.
