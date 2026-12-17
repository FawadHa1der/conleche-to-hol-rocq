(** The emitted find_rule loop returns an in-range element of its
    eleven-word table. Keep the same word arithmetic as the checker,
    including possible wraparound. Adapted from AguaLPendingPoolTrim. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLBceLoads AguaLEnvPromoteCv AguaCheckerSourcePart015 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLEnvPromoteCv.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempRuleLookup.
Local Notation P := AguaCheckerSourceProgram.
Definition addr base j := add base (mul (W 11) j).
Definition pointer := Binary BAdd (Var 0) (Binary BMul (Const (W 11)) (Var 3)).
Definition scan := While (Compare Ult (Var 3) (Var 1))
  (Seq (Ite (Compare Eq (Ld64 136 pointer) (Var 2))
            (Return [Const (W 1);pointer]) Skip)
       (Assign 3 (Binary BAdd (Var 3) (Const (W 1))))).
Lemma code : lookup P "find_rule" = Some AguaCheckerSourceFn0510.
Proof. reflexivity. Qed.
Lemma layout : body AguaCheckerSourceFn0510 =
  Seq (Assign 3 (Const (W 0))) (Seq scan (Return [Const (W 0);Const (W 0)])).
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add mul ld64 run invoke X64Words.eqb.
Definition Result base n vs := exists j,
  U j < U n /\ hd (W 0) (tl vs) = addr base j.
Local Ltac reduce_loop H := cbn [scan pointer step evalC evalCmp evalArgs evalE evalBin bind] in H.
Lemma loop k s t vs :
  exec P k scan s = Ok (Returned vs,t) -> Result (locals s 0) (locals s 1) vs.
Proof.
  revert s. induction k as [|k IH];intros s Run;[discriminate|].
  rewrite exec_unroll in Run. reduce_loop Run.
  destruct (U (locals s 3) <? U (locals s 1)) eqn:Inside;reduce_loop Run;[|discriminate].
  destruct (ld64 (heap s) (tier0 136) (add (locals s 0) (mul (W 11) (locals s 3))))
    as [h|err];reduce_loop Run;[|discriminate].
  destruct (X64Words.eqb h (locals s 2));reduce_loop Run.
  - injection Run as Reply Last. subst vs. exists (locals s 3).
    exact (conj (proj1 (Z.ltb_lt _ _) Inside) eq_refl).
  - exact (IH (setLoc s 3 (add (locals s 3) (W 1))) Run).
Qed.
Theorem selected k base n h m vs t :
  run P k "find_rule" [base;n;h] m = Ok (vs,t) ->
  hd (W 0) vs <> W 0 -> Result base n vs.
Proof.
  intros Run Hit.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Values & _).
  destruct k as [|k];[discriminate|]. rewrite layout,exec_unroll in Body.
  change (step P (exec P k) (Seq scan (Return [Const (W 0);Const (W 0)]))
    (setLoc (State m (localsInit [base;n;h])) 3 (W 0)) = Ok (sig,last)) in Body.
  cbn [step] in Body. destruct (bind_ok Body) as [[flag mid] [Scan Rest]].
  subst vs. destruct flag as [| |reply];cbn [step evalArgs evalE bind] in Rest;
    injection Rest as Signal Final;subst sig.
  - contradiction (Hit eq_refl).
  - contradiction (Hit eq_refl).
  - exact (loop (Datatypes.S k) (setLoc (State m (localsInit [base;n;h])) 3 (W 0))
      mid reply Scan).
Qed.
End AguaLPendingTempRuleLookup.
Print Assumptions AguaLPendingTempRuleLookup.selected.
