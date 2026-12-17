(** The actual inlined intern_nstr head. The generated loop uses
    temporaries 9--14 in the caller's frame.
    The two true guards consume exactly two recursive continuations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL
  AguaLArenaGrowHash AguaLArenaPoolHash AguaLArenaStringInternCode
  AguaCheckerInlinedPart025 AguaCheckerInlinedProgram
  X64RomCommitSource X64InternalNstr X64NstrHash.
Import ListNotations X64Words X64CompilerBin AguaL
  AguaLArenaGrowHash AguaLArenaPoolHash AguaLArenaStringInternCode
  X64RomCommitSource X64InternalNstr X64NstrHash.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInitialReaderHash.

Definition hashBody :=
  Seq (Assign 12 (Binary BMul (Binary BXor (Var 12)
    (Ld64T 0 (Var 13) (Binary BAdd (Var 14) (Var 11)))) (Const fnvPrime)))
    (Assign 11 (Binary BAdd (Var 11) (Const (W 1)))).
Definition hashWhile := While (Compare Ult (Var 11) (Var 10)) hashBody.
Definition hashFinish := Seq (Assign 3 (Var 12)) Skip.
Definition hashZeros := Seq (Assign 11 (Const (W 0)))
  (Seq (Assign 11 (Const (W 0))) (Seq (Assign 11 (Const (W 0))) Skip)).
Definition hashSetup := Seq (Assign 9 (Var 1)) (Seq (Assign 10 (Var 2)) Skip).
Definition hashBounds :=
  Compare Ult (Binary BSub (Const (W 1099511627776)) (Var 14)) (Var 10).
Definition hashSlice := Seq (Assign 12 (Const fnvSeed))
  (Seq (Assign 13 (Binary BShr (Var 9) (Const (W 40))))
    (Seq (Assign 14 (Binary BAnd (Var 9) (Const (W 1099511627775))))
      (Ite hashBounds (Stop (Const (W 564)))
        (Seq Skip (Seq hashWhile hashFinish))))).
Definition hashPrefix := Seq (Seq hashZeros (Seq hashSetup hashSlice))
  (Assign 3 (Binary BMul (Binary BXor (Var 3) (Var 0)) (Const fnvPrime))).

Lemma hash_shape : body AguaCheckerInlinedFn0826 = Seq hashPrefix nstrTail.
Proof. reflexivity. Qed.

Definition seedZero m :=
  let s := State m (localsInit nstrArgs) in
  setLoc (setLoc (setLoc s 11 (W 0)) 11 (W 0)) 11 (W 0).
Definition seeded m :=
  let s := setLoc (setLoc (seedZero m) 9 (W 0)) 10 (W 2) in
  setLoc (setLoc (setLoc s 12 fnvSeed) 13 (W 0)) 14 (W 0).
Definition hashStep s v :=
  setLoc (setLoc s 12 (poolHashStep (locals s 12) v)) 11 (add (locals s 11) (W 1)).
Definition hashRead m := hashStep (hashStep (seeded m) (W 69)) (W 113).
Definition hashed m := setLoc (setLoc (hashRead m) 3 litEq) 3 nstrEq.

Local Opaque ld64 advancedHeap.
Lemma hash_body p k s v :
  ld64 (heap s) (tierA 0 (locals s 13)) (add (locals s 14) (locals s 11)) = Ok v ->
  step p k hashBody s = Ok (Normal,hashStep s v).
Proof.
  intro Load. unfold hashBody. cbn [step evalE bind evalBin]. fold add.
  rewrite Load. reflexivity.
Qed.

Local Opaque hashBody.
Lemma hash_more p k s v :
  evalC (Compare Ult (Var 11) (Var 10)) s = Ok true ->
  ld64 (heap s) (tierA 0 (locals s 13)) (add (locals s 14) (locals s 11)) = Ok v ->
  step p k hashWhile s = k hashWhile (hashStep s v).
Proof.
  intros Guard Load. unfold hashWhile at 1. cbn [step].
  rewrite Guard. cbn [bind]. rewrite (hash_body p k s v Load). reflexivity.
Qed.

Lemma hash_two p k m :
  ld64 m (tier0 0) (W 0) = Ok (W 69) ->
  ld64 m (tier0 0) (W 1) = Ok (W 113) ->
  step p (exec p (Datatypes.S (Datatypes.S k))) hashWhile (seeded m) =
    Ok (Normal,hashRead m).
Proof.
  intros E q.
  rewrite (hash_more p _ (seeded m) (W 69) eq_refl E), exec_unroll.
  rewrite (hash_more p _ (hashStep (seeded m) (W 69)) (W 113) eq_refl q).
  reflexivity.
Qed.

Local Opaque hashWhile hashFinish.
Lemma hash_head p k m :
  step p k (Seq hashZeros (Seq hashSetup hashSlice)) (State m (localsInit nstrArgs)) =
  step p k (Seq hashWhile hashFinish) (seeded m).
Proof. reflexivity. Qed.

Local Transparent hashFinish.
Local Lemma hash_end_fields p k s h v :
  locals s 12 = h -> locals s 0 = v ->
  step p k (Seq hashFinish
    (Assign 3 (Binary BMul (Binary BXor (Var 3) (Var 0)) (Const fnvPrime)))) s =
    Ok (Normal,setLoc (setLoc s 3 h) 3 (poolHashStep h v)).
Proof.
  intros Hash Prefix.
  change (Ok (Normal,setLoc (setLoc s 3 (locals s 12)) 3
    (poolHashStep (locals s 12) (locals s 0))) =
    Ok (Normal,setLoc (setLoc s 3 h) 3 (poolHashStep h v))).
  rewrite Hash, Prefix. reflexivity.
Qed.
Local Opaque poolHashStep.
Lemma hash_end p k m :
  step p k (Seq hashFinish
    (Assign 3 (Binary BMul (Binary BXor (Var 3) (Var 0)) (Const fnvPrime))))
    (hashRead m) = Ok (Normal,hashed m).
Proof.
  exact (hash_end_fields p k (hashRead m) litEq (W 0) eq_refl eq_refl).
Qed.

Local Lemma seq_transfer p f a b s t x :
  step p f a s = step p f b t ->
  step p f (Seq a x) s = step p f (Seq b x) t.
Proof. intro E. cbn [step]. rewrite E. reflexivity. Qed.

Theorem generated_hash p k input pins :
  let m := advancedHeap input pins in
  step p (exec p (Datatypes.S (Datatypes.S k))) hashPrefix (State m (localsInit nstrArgs)) =
    Ok (Normal,hashed m).
Proof.
  intro m. destruct (advanced_pool input pins) as [E q].
  pose (f := exec p (Datatypes.S (Datatypes.S k))).
  assert (First : step p f (Seq hashZeros (Seq hashSetup hashSlice)) (State m (localsInit nstrArgs)) =
    step p f hashFinish (hashRead m)).
  { rewrite hash_head. cbn [step]. unfold f. rewrite (hash_two p k m E q). reflexivity. }
  unfold hashPrefix.
  pose proof (seq_transfer p f _ _ _ _
    (Assign 3 (Binary BMul (Binary BXor (Var 3) (Var 0)) (Const fnvPrime))) First) as Link.
  exact (eq_trans Link (hash_end p f m)).
Qed.

End AguaLInitialReaderHash.
