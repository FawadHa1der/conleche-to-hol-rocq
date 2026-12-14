(** Concrete persistent miss and closed scratch branch in the generated
    anonymous interner. The two sibling calls receive the same fuel. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLProgramRun
  AguaLCheckModeProgram AguaLCheckLoadedPresize AguaLCheckLoadedIntern
  AguaLArenaNullaryFind AguaLArenaNullaryInternCode AguaCheckerNullaryIntern
  AguaLCommonNanon AguaLCheckLoadedNanonFind AguaCheckerInlinedProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLProgramRun
  AguaLCheckModeProgram AguaLCheckLoadedPresize AguaLCheckLoadedIntern
  AguaLArenaNullaryFind AguaLArenaNullaryInternCode AguaLCommonNanon
  AguaLCheckLoadedNanonFind.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCheckLoadedNanon.

Lemma inlined_nanon_lookup :
  lookup AguaCheckerInlinedProgram "intern_nanon" =
    Some (exactNullaryIntern "nanon_find" "nanon_push").
Proof. rewrite (proj1 intern_bindings), checker_intern_nanon_definition. reflexivity. Qed.

Local Opaque AguaCheckerInlinedProgram presized ld64 nullaryHash.
Lemma scratch_closed input pins :
  ld64 (presized input pins) (tier0 1) (W 1) = Ok (W 0).
Proof.
  apply presized_zero_read.
  - cbn [In]. unfold tier0. intuition discriminate.
  - rewrite (proj2 nanon_sizes). reflexivity.
Qed.

Definition missed m :=
  setLocs (setLoc (State m (localsInit [])) 0 nullaryHash)
    [2%nat;3%nat;4%nat;5%nat] [W 0;W 0;W 7;W 0].
Definition pushTail := Seq (nullaryPushCall "nanon_push" (W 0)) (nullaryReturn (W 0)).
Definition pushResult (r : result (list word * mem)) :=
  match r with
  | Error e => Error e
  | Ok (values,m) => Ok ([add (W 0) (hd (W 0) values)],m)
  end.

Lemma missed_return p k m :
  bodyResult (step p (exec p k) pushTail (missed m)) =
    pushResult (run p k "nanon_push" [W 0;W 7] m).
Proof.
  unfold pushTail, nullaryPushCall.
  rewrite (call_resume p k [3%nat] "nanon_push" [Const (W 0); Var 4]
    (nullaryReturn (W 0)) (missed m) [W 0;W 7] eq_refl).
  change (heap (missed m)) with m.
  destruct (run p k "nanon_push" [W 0;W 7] m) as [[values final]|e]; reflexivity.
Qed.

Lemma nanon_to_push input pins k :
  let p := AguaCheckerInlinedProgram in
  let m := presized input pins in
  let call := exec p (Datatypes.S k) in
  step p call (nullaryInternBody "nanon_find" "nanon_push") (State m (localsInit [])) =
    step p call pushTail (missed m).
Proof.
  cbn zeta. unfold nullaryInternBody. fold pushTail.
  Local Opaque pushTail.
  pose proof (invoke_nanon_find input pins k (locals (setLoc
    (State (presized input pins) (localsInit [])) 0 nullaryHash))) as Found.
  unfold nullaryFindCall. cbn [step evalArgs evalE bind]. unfold setLoc in Found |- *.
  cbn [step evalArgs evalE bind heap locals Nat.eqb] in Found |- *.
  rewrite Found.
  unfold nullaryHit, nullaryOpen.
  cbn [bind step evalE evalC heap setLocs setLoc locals Nat.eqb hd tl].
  change (evalCmp Ne (W 0) (W 0)) with false.
  cbn [bind step evalE evalC heap setLocs setLoc locals Nat.eqb hd tl].
  rewrite scratch_closed. reflexivity.
Qed.

Theorem run_first_intern_nanon input pins k :
  run AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S k)) "intern_nanon" []
    (presized input pins) =
  pushResult (run AguaCheckerInlinedProgram (Datatypes.S k) "nanon_push" [W 0;W 7]
    (presized input pins)).
Proof.
  rewrite (@run_lookup _ _ _ _ [] _ inlined_nanon_lookup), exec_unroll.
  cbn [body exactNullaryIntern]. rewrite nanon_to_push. apply missed_return.
Qed.
End AguaLCheckLoadedNanon.
Print Assumptions AguaLCheckLoadedNanon.run_first_intern_nanon.
