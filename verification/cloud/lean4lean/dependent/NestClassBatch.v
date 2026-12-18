(** Batched heterogeneous queries at one fixed true proposition.

    The output expression is already in weak head normal form. There is
    only one outer redex in its type annotation, whose contraction gives
    the same identity proof even on invalid inputs. A check at the fixed
    type (or just existence of any typing) succeeds exactly when the two
    lists have the same length and all corresponding raw judgments agree.
    Distinguishing lengths uses the sort domain of the final bottom. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StratChain Classifier Injectivity NestClassPure NestClassGuard.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Record Claim := claim { telescope : list VExpr; asserted : VExpr; subject : VExpr }.

Definition agrees E U l r :=
  VIsDefEqCtx E U [] (telescope l) (telescope r) /\
  SortedEq E U (telescope l) (asserted l) (asserted r) /\
  VIsDefEq E U (telescope l) (subject l) (subject r) (asserted l).

Definition seal_claim l := classify (telescope l) (asserted l) (subject l).
Fixpoint pack_claims (xs : list Claim) :=
  match xs with
  | [] => strat_bottom
  | l :: ls => VForallE (seal_claim l) (vlift (pack_claims ls))
  end.

Definition demand xs ys := guard (pack_claims xs) (pack_claims ys) strat_bottom.
Definition batch xs ys := identity_at (demand xs ys).
Definition fixed_type := repeat_type strat_bottom.
Definition fixed_proof := identity_at strat_bottom.

(** Raw equations for the shape of the output. No assumptions about
    scoping, validity of levels or typability of inputs are used here. *)
Theorem batch_whnf E U pat xs ys : VWHNF E U pat [] (batch xs ys).
Proof. apply VWHNF_lam. Qed.

Theorem demand_contract E U pat xs ys :
  VWHRed E U pat [] (demand xs ys) strat_bottom.
Proof.
  pose proof (@VWHR_beta E U pat [] (repeat_type (pack_claims ys))
    (vlift strat_bottom) (identity_at (pack_claims xs))) as h.
  unfold vinst0, vlift in h. now rewrite vinst_vliftN_one in h.
Qed.

Theorem batch_contract E U pat xs ys :
  VParRedT E U pat [] (batch xs ys) fixed_proof.
Proof.
  apply VPRT_lam; [|constructor].
  exact (VWHRed_parRed (demand_contract E U pat xs ys)).
Qed.

Theorem fixed_true E U :
  VHasType E U [] fixed_type (VSort VLZero) /\ VHasType E U [] fixed_proof fixed_type.
Proof.
  split.
  - eapply VDF_defeqDF with (A := VSort (VLIMax VLZero VLZero)).
    + apply VDF_sortDF; [now split|exact I|intro; reflexivity].
    + exact (VDF_forallEDF (strat_bottom_typed E U [])
        (strat_bottom_typed E U [strat_bottom])).
  - exact (identity_at_typed (strat_bottom_typed E U [])).
Qed.

Section Pure.
Context {E : VEnv} (p : VEnvPureWF E).
Let wf := VEnvPureWF_wf p.
Let inj := pure_injectivity p.

Lemma nil_apart U l ls : ~ VIsDefEqU E U [] (pack_claims []) (pack_claims (l :: ls)).
Proof.
  intro h. destruct (@VIsDefEqU_forallE_inv E U [] (VSort VLZero) (VBVar 0)
    (seal_claim l) (vlift (pack_claims ls)) wf inj I h) as [[u dom] _].
  unfold seal_claim in dom.
  destruct (classify_outer (telescope l) (asserted l) (subject l)) as [A [B eq]].
  rewrite eq in dom.
  exact (@defeq_sort_forallE_inv E inj U [] VLZero A B I (ex_intro _ _ dom)).
Qed.

Theorem pack_claims_forward U xs ys :
  Forall2 (agrees E U) xs ys ->
  VIsDefEq E U [] (pack_claims xs) (pack_claims ys) (VSort VLZero).
Proof.
  induction 1 as [|l r ls rs ok _ ih].
  - apply strat_bottom_typed.
  - pose proof (proj2 (@classify_pure_heterogeneous E p U
      (telescope l) (telescope r) (asserted l) (asserted r) (subject l) (subject r))
      ok) as eq.
    eapply VDF_defeqDF with (A := VSort (VLIMax VLZero VLZero)).
    + apply VDF_sortDF; [now split|exact I|intro; reflexivity].
    + exact (VDF_forallEDF eq (VIsDefEq_weak (seal_claim l) (VEnvWF_closed wf) ih)).
Qed.

Theorem pack_claims_exact U xs ys :
  VIsDefEqU E U [] (pack_claims xs) (pack_claims ys) <->
  Forall2 (agrees E U) xs ys.
Proof.
  split; [|intro h; exists (VSort VLZero); now apply pack_claims_forward].
  revert ys. induction xs as [|l ls ih]; intros [|r rs] h.
  - constructor.
  - exfalso. exact (@nil_apart U r rs h).
  - exfalso. exact (@nil_apart U l ls (VIsDefEqU_symm h)).
  - destruct (@VIsDefEqU_forallE_inv E U [] (seal_claim l) (vlift (pack_claims ls))
      (seal_claim r) (vlift (pack_claims rs)) wf inj I h) as [[u dom] [v cod]].
    constructor.
    + exact (pure_classified_parts p (ex_intro _ u dom)).
    + apply ih. apply (proj1 (@defeq_weakN_iff E inj U 1 0 [] [seal_claim l]
        (pack_claims ls) (pack_claims rs)
        (@strat_cons E U [] _ _ I (VIsDefEq_refl_l dom)) (VCtxLiftN_one _ []))).
      exists (VSort v). exact cod.
Qed.

Lemma demand_exact U xs ys :
  VExprWF E U [] (demand xs ys) <-> Forall2 (agrees E U) xs ys.
Proof.
  split.
  - intros [T ht]. apply pack_claims_exact.
    destruct (@guard_inv E U [] _ _ _ _ wf inj I ht) as [[u eq] _].
    exists (VSort u). exact eq.
  - intro h. exists (VSort VLZero).
    exact (VIsDefEq_refl_l (guard_beta wf (ex_intro _ VLZero (pack_claims_forward h))
      (strat_bottom_typed E U []))).
Qed.

Lemma batch_inverse U xs ys :
  VExprWF E U [] (batch xs ys) -> Forall2 (agrees E U) xs ys.
Proof.
  intros [T h]. destruct (@VHasType_lam_inv E U [] _ _ _ wf I h) as [[u hq] _].
  apply demand_exact. now exists (VSort u).
Qed.

Theorem batch_equal U xs ys :
  VIsDefEq E U [] (batch xs ys) fixed_proof fixed_type <-> Forall2 (agrees E U) xs ys.
Proof.
  split; [intro h; apply batch_inverse; exists fixed_type; exact (VIsDefEq_refl_l h)|].
  intro h.
  pose proof (guard_beta wf (ex_intro _ VLZero (pack_claims_forward h))
    (strat_bottom_typed E U [])) as d.
  pose proof (VDF_lamDF (VDF_symm d) (@VHasType_bvar E U _ 0 _
    (VLookupZero strat_bottom []))) as eq.
  exact (VDF_symm eq).
Qed.

Theorem batch_exact U xs ys :
  VHasType E U [] (batch xs ys) fixed_type <-> Forall2 (agrees E U) xs ys.
Proof.
  split; [intro h; apply batch_inverse; now exists fixed_type|].
  intro h. exact (VIsDefEq_refl_l (proj2 (batch_equal _ _ _) h)).
Qed.

Theorem batch_some U xs ys :
  VExprWF E U [] (batch xs ys) <-> Forall2 (agrees E U) xs ys.
Proof.
  split; [apply batch_inverse|]. intro h. exists fixed_type. now apply batch_exact.
Qed.

Theorem batch_all_types U xs ys A :
  VHasType E U [] (batch xs ys) A <->
  Forall2 (agrees E U) xs ys /\ VHasType E U [] fixed_proof A.
Proof.
  split.
  - intro h. pose proof (batch_inverse (ex_intro _ A h)) as ok.
    split; [exact ok|].
    exact (VIsDefEq_refl_r (@VIsDefEqU_of_l E U [] _ _ _ wf inj I
      (ex_intro _ fixed_type (proj2 (batch_equal _ _ _) ok)) h)).
  - intros [ok h]. exact (VIsDefEq_refl_r (@VIsDefEqU_of_l E U [] _ _ _ wf inj I
      (ex_intro _ fixed_type (VDF_symm (proj2 (batch_equal _ _ _) ok))) h)).
Qed.
End Pure.

Print Assumptions batch_whnf.
Print Assumptions batch_contract.
Print Assumptions fixed_true.
Print Assumptions pack_claims_exact.
Print Assumptions batch_equal.
Print Assumptions batch_exact.
Print Assumptions batch_some.
Print Assumptions batch_all_types.
