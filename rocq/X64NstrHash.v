(** First intern_nstr call on the two copied pool words. Prove that the
    original lit_hash invocation returns, including its slice check and
    both checked loads. No premise about a successful source run. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLProgramRun
  AguaLAbiLayout AguaLAbiBinaryCode AguaLCheckLoadedNanonPush
  AguaLArenaGrowHash AguaLArenaPoolHash AguaLArenaPoolResolve
  AguaLArenaStringReadCode AguaLArenaStringInternCode
  AguaCheckerSourceProgram AguaCheckerSourcePart025 AguaCheckerSourcePart029
  X64RomArenaSource X64RomCopyPrepSource X64RomCommitSource X64InternalNstr.
Import ListNotations X64Words X64CompilerBin AguaL AguaLProgramRun
  AguaLAbiLayout AguaLAbiBinaryCode AguaLCheckLoadedNanonPush
  AguaLArenaGrowHash AguaLArenaPoolHash AguaLArenaPoolResolve
  AguaLArenaStringReadCode AguaLArenaStringInternCode
  X64RomArenaSource X64RomCopyPrepSource X64RomCommitSource X64InternalNstr.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64NstrHash.

Lemma hash_lookup : lookup AguaCheckerSourceProgram "lit_hash" = Some exactLitHash.
Proof.
  change (lookup AguaCheckerSourceProgram "lit_hash" = Some AguaCheckerSourceFn0930).
  reflexivity.
Qed.

Definition nstrDecl :=
  exactStringIntern "lit_hash" "nstr_find" "nstr_push" (W 67108864) (W 2214592512).
Lemma intern_lookup : lookup AguaCheckerSourceProgram "intern_nstr" = Some nstrDecl.
Proof.
  change (lookup AguaCheckerSourceProgram "intern_nstr" = Some AguaCheckerSourceFn0826).
  reflexivity.
Qed.

Local Opaque abiFuel abiFuelM AguaCheckerSourceProgram nanonPushed.
Lemma nstr_fuel : exists k, abiFuelM = Datatypes.S (Datatypes.S (Datatypes.S k)).
Proof.
  assert (Room : (3 <= abiFuelM)%nat).
  { apply Nat2Z.inj_le. rewrite abi_fuel_binary. change (3 <= 4611686018427387902). lia. }
  exists (abiFuelM - 3)%nat. lia.
Qed.

Lemma advanced_pool input pins :
  ld64 (advancedHeap input pins) (tier0 0) (W 0) = Ok (W 69) /\
  ld64 (advancedHeap input pins) (tier0 0) (W 1) = Ok (W 113).
Proof.
  pose proof (arena_words input pins) as Size.
  change (let data := words (nanonPushed input pins) (tier0 0) in
    let pool := setZ (setZ data 0 (W 69)) 1 (W 113) in
    checked (getZ pool 0) = Ok (W 69) /\ checked (getZ pool 1) = Ok (W 113)).
  destruct (words (nanonPushed input pins) (tier0 0)) as [|a [|b rest]];
    [discriminate Size | discriminate Size | split; reflexivity].
Qed.

Definition litEq := poolHashStep (poolHashStep fnvSeed (W 69)) (W 113).
Definition nstrEq := poolHashStep litEq (W 0).
Lemma hash_values :
  litEq = W 647175875755122083 /\ nstrEq = W 15637325948243958777.
Proof. vm_compute. split; reflexivity. Qed.

Definition litStart m := sliceResolveState
  (setLoc (State m (localsInit [W 0;W 2])) 3 fnvSeed) 0 4 5.
Definition litNext s v := setLoc
  (setLoc s 3 (poolHashStep (locals s 3) v)) 2 (add (locals s 2) (W 1)).

Local Opaque advancedHeap ld64.
Lemma hash_load p k s v :
  ld64 (heap s) (tierA 0 (locals s 4)) (add (locals s 5) (locals s 2)) = Ok v ->
  step p k litHashBody s = Ok (Normal,litNext s v).
Proof.
  intro Read. unfold litHashBody. cbn [step evalE bind evalBin]. fold add.
  rewrite Read. reflexivity.
Qed.

Local Opaque litHashBody.
Lemma hash_more p k s v :
  evalC (Compare Ult (Var 2) (Var 1)) s = Ok true ->
  ld64 (heap s) (tierA 0 (locals s 4)) (add (locals s 5) (locals s 2)) = Ok v ->
  step p k litHashLoop s = k litHashLoop (litNext s v).
Proof.
  intros Guard Read. unfold litHashLoop at 1. cbn [step].
  rewrite Guard. cbn [bind]. rewrite (hash_load p k s v Read). reflexivity.
Qed.

Lemma hash_loop p k m :
  ld64 m (tier0 0) (W 0) = Ok (W 69) -> ld64 m (tier0 0) (W 1) = Ok (W 113) ->
  step p (exec p (Datatypes.S (Datatypes.S k))) litHashLoop (litStart m) =
    Ok (Normal,litNext (litNext (litStart m) (W 69)) (W 113)).
Proof.
  intros E q.
  rewrite (hash_more p _ (litStart m) (W 69) eq_refl E), exec_unroll.
  rewrite (hash_more p _ (litNext (litStart m) (W 69)) (W 113) eq_refl q).
  reflexivity.
Qed.

Local Opaque litHashLoop sliceResolve.
Lemma hash_invoke p name k m loc :
  lookup p name = Some exactLitHash ->
  ld64 m (tier0 0) (W 0) = Ok (W 69) -> ld64 m (tier0 0) (W 1) = Ok (W 113) ->
  invoke p (exec p (Datatypes.S (Datatypes.S (Datatypes.S k)))) name
    [W 0;W 2] (State m loc) = Ok ([litEq], State m loc).
Proof.
  intros Lookup E q. unfold invoke. rewrite Lookup, exec_unroll.
  cbn [exactLitHash body step evalE bind heap].
  assert (Slice :
    step p (exec p (Datatypes.S (Datatypes.S k))) (sliceResolve 0 1 4 5)
      (setLoc (State m (localsInit [W 0;W 2])) 3 fnvSeed) = Ok (Normal,litStart m)).
  { rewrite slice_resolve_step by discriminate. reflexivity. }
  rewrite Slice. cbn [bind]. rewrite (hash_loop p k m E q). reflexivity.
Qed.

Definition hashDone m :=
  setLoc (setLoc (State m (localsInit nstrArgs)) 3 litEq) 3 nstrEq.
Definition nstrTail :=
  stringInternTail "nstr_find" "nstr_push" (W 67108864) (W 2214592512).
Definition sourceResult (r : result (signal * state)) :=
  match r with
  | Ok (sig,s) => Ok (retVal sig,heap s)
  | Error e => Error e
  end.

Lemma first_hash input pins :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram abiFuelM)
    (stringInternHash "lit_hash") (State (advancedHeap input pins) (localsInit nstrArgs)) =
    Ok (Normal,hashDone (advancedHeap input pins)).
Proof.
  destruct nstr_fuel as [k Fuel]. destruct (advanced_pool input pins) as [E q].
  rewrite Fuel. unfold stringInternHash. cbn [step evalArgs evalE bind locals].
  change (localsInit nstrArgs 1) with (W 0).
  change (localsInit nstrArgs 2) with (W 2).
  rewrite (hash_invoke _ _ k _ _ hash_lookup E q). reflexivity.
Qed.

Local Opaque stringInternHash stringInternTail.
Theorem nstr_after_hash input pins :
  nstrRun input pins = sourceResult
    (step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram abiFuelM)
      nstrTail (hashDone (advancedHeap input pins))).
Proof.
  unfold nstrRun. rewrite (@run_lookup _ _ _ _ _ _ intern_lookup), <- nstr_source_fuel,
    exec_unroll.
  cbn [nstrDecl exactStringIntern body stringInternBody step].
  rewrite first_hash. reflexivity.
Qed.
End X64NstrHash.
Print Assumptions X64NstrHash.advanced_pool.
Print Assumptions X64NstrHash.hash_invoke.
Print Assumptions X64NstrHash.first_hash.
Print Assumptions X64NstrHash.nstr_after_hash.
