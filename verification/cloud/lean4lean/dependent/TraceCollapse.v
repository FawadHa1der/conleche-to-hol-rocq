(** One universe-polymorphic, head-preserving equation suffices to
    collapse all typing distinctions in the pinned declaration relation.
    No equation directly relates two sorts or a sort to a product. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Universes SemanticModel DeclarativeTyping
  TypingLemmas SubstTheory PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import TraceBoundary.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

(** Both sides live at level u + 2. The large common domain makes this
    possible even when the codomains live at different levels. *)
Definition flatten (u v : VLevel) := VForallE (VSort (VLSucc u)) (VSort v).
Definition flatten_rule : VDefEq :=
  {| vdf_uvars := 1;
     vdf_lhs := flatten (VLParam 0) (VLParam 0);
     vdf_rhs := flatten (VLParam 0) VLZero;
     vdf_type := VSort (VLSucc (VLSucc (VLParam 0))) |}.

Lemma flatten_typed E U u v :
  vlevel_wf U u -> vlevel_wf U v -> vlevel_le v u ->
  VHasType E U [] (flatten u v) (VSort (VLSucc (VLSucc u))).
Proof.
  intros hu hv le.
  apply VDF_defeqDF with
    (A := VSort (VLIMax (VLSucc (VLSucc u)) (VLSucc v)))
    (u := VLSucc (VLIMax (VLSucc (VLSucc u)) (VLSucc v))).
  - apply VDF_sortDF; [now split|exact hu|].
    intro ls. change (Nat.max (S (S (vlevel_eval ls u))) (S (vlevel_eval ls v)) =
                      S (S (vlevel_eval ls u))).
    apply Nat.max_l. apply le_n_S. exact (Nat.le_trans _ _ _ (le ls) (Nat.le_succ_diag_r _)).
  - apply VDF_forallEDF; apply VHasType_sort; assumption.
Qed.

Theorem flatten_wf E : VDefEqWF E flatten_rule.
Proof.
  split.
  - apply flatten_typed; [exact (Nat.lt_0_succ 0)|exact (Nat.lt_0_succ 0)|apply vlevel_le_refl].
  - split.
    + apply flatten_typed; [exact (Nat.lt_0_succ 0)|exact I|intro; apply Nat.le_0_l].
    + unfold vclosed. cbn. tauto.
Qed.

Theorem flatten_trace :
  exists E, VEnvDeclsWF [VDInduct (with_equation eqInductDecl flatten_rule)] E /\
            venv_defeqs E flatten_rule.
Proof.
  pose proof (with_equation_wf _ _ _ eqInductDecl_WF_empty (flatten_wf _)) as hw.
  destruct (exists_addInduct hw) as [E add].
  exists E. split.
  - eapply VEnvDeclsWF_decl; [exact (@VDeclWF_induct _ _ _ hw add)|constructor].
  - exact (addInduct_iotas add (or_introl eq_refl)).
Qed.

Section Collapse.
Context {E : VEnv} (wf : VEnvWF E) (extra : venv_defeqs E flatten_rule).
Context {U : nat} {G : list VExpr} (wg : VCtxWF E U G).

Lemma flatten_instance u :
  vlevel_wf U u ->
  VIsDefEq E U G (flatten u u) (flatten u VLZero) (VSort (VLSucc (VLSucc u))).
Proof.
  intro hu. exact (@VDF_extra E U G flatten_rule [u] extra
                    (Forall_cons u hu (Forall_nil _)) eq_refl).
Qed.

(** The beta expansion p(A) of A has type Prop by changing the
    function's result type before application. Beta still gives an
    equality p(A) = A in the original, possibly large universe. *)
Definition as_prop u A :=
  VApp (VLam (VSort (VLSucc u)) (vlift A)) (VSort u).

Lemma as_prop_spec A u :
  VHasType E U G A (VSort u) ->
  VHasType E U G (as_prop u A) (VSort VLZero) /\
  VIsDefEq E U G (as_prop u A) A (VSort u).
Proof.
  intro ta. pose proof (VIsDefEq_sort_r wf wg ta) as hu.
  pose proof (VIsDefEq_weak (VSort (VLSucc u)) (VEnvWF_closed wf) ta) as body.
  pose proof (@VHasType_sort E U G u hu) as argument.
  split.
  - refine (@VHasType_app E U G _ _ _ (VSort VLZero) _ argument).
    apply (VDF_defeqDF (flatten_instance hu)).
    exact (VHasType_lam (@VHasType_sort E U G (VLSucc u) hu) body).
  - pose proof (VDF_beta body argument) as beta.
    unfold vlift, vinst0 in beta. rewrite vinst_vliftN_one in beta. exact beta.
Qed.

(** Every proposition is a proof of p(Prop). *)
Lemma propositions_coincide P Q :
  VHasType E U G P (VSort VLZero) ->
  VHasType E U G Q (VSort VLZero) ->
  VIsDefEq E U G P Q (VSort VLZero).
Proof.
  intros hp hq. destruct (as_prop_spec (@VHasType_sort E U G VLZero I)) as [pp eq].
  apply (VDF_defeqDF eq). apply (VDF_proofIrrel pp);
    now apply (VDF_defeqDF (VDF_symm eq)).
Qed.

Theorem flatten_retype x A B :
  VHasType E U G x A -> VIsType E U G B -> VHasType E U G x B.
Proof.
  intros tx [v tb]. destruct (VIsDefEq_isType wf wg tx) as [u ta].
  destruct (as_prop_spec ta) as [pa ea].
  destruct (as_prop_spec tb) as [pb eb].
  exact (VDF_defeqDF eb (VDF_defeqDF (propositions_coincide pa pb)
          (VDF_defeqDF (VDF_symm ea) tx))).
Qed.

Lemma flatten_any_type x :
  VExprWF E U G x -> VIsType E U G x.
Proof.
  intros [A ta]. exists VLZero.
  apply (flatten_retype ta). exists (VLSucc VLZero). apply VHasType_sort. exact I.
Qed.

Theorem flatten_all x y T :
  VExprWF E U G x -> VExprWF E U G y -> VExprWF E U G T ->
  VIsDefEq E U G x y T.
Proof.
  intros [A tx] [B ty] tt.
  destruct (flatten_any_type tt) as [u tu].
  destruct (as_prop_spec tu) as [pt et]. apply (VDF_defeqDF et).
  apply (VDF_proofIrrel pt); eapply flatten_retype; [exact tx|eexists; exact pt|exact ty|eexists; exact pt].
Qed.
End Collapse.

Theorem one_rule_breaks_both_heads :
  exists E, VEnvDeclsWF [VDInduct (with_equation eqInductDecl flatten_rule)] E /\
    VIsDefEq E 0 [] (VSort VLZero) (VSort (VLSucc VLZero)) (VSort VLZero) /\
    VIsDefEq E 0 [] (VSort VLZero) (flatten VLZero VLZero) (VSort VLZero) /\
    ~ DefEqInjectivity E.
Proof.
  destruct flatten_trace as [E [tr eq]].
  pose proof (VEnvDeclsWF_to_VEnvWF tr) as wf.
  pose proof (@flatten_all E wf eq 0 [] I) as all.
  assert (a : VExprWF E 0 [] (VSort VLZero)) by (eexists; apply VHasType_sort; exact I).
  assert (b : VExprWF E 0 [] (VSort (VLSucc VLZero))) by (eexists; apply VHasType_sort; exact I).
  assert (c : VExprWF E 0 [] (flatten VLZero VLZero))
    by (eexists; apply flatten_typed; [exact I|exact I|apply vlevel_le_refl]).
  exists E. split; [exact tr|].
  split; [exact (all _ _ _ a b a)|]. split; [exact (all _ _ _ a c a)|].
  intro inj.
  pose proof (@defeq_sort_inv E inj 0 [] _ _ I (ex_intro _ _ (all _ _ _ a b a)) []) as bad.
  discriminate.
Qed.

Print Assumptions flatten_wf.
Print Assumptions flatten_trace.
Print Assumptions as_prop_spec.
Print Assumptions propositions_coincide.
Print Assumptions flatten_retype.
Print Assumptions flatten_all.
Print Assumptions one_rule_breaks_both_heads.
