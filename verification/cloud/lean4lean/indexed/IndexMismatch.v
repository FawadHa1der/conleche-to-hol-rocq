(** Recover information about the actual index, including at a motive
    universe whose recursor computes a proposition from a proof. *)
From Stdlib Require Import List Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import IndexedDecl IndexedHistory IndexedDelta IndexedExtension
  Injectivity StratChain StratGeneric WeakHead Conservative Interpret ExecutableIota CallReader.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

(** The ordinary theory exposes B and C as axioms and F as a definition.
    First remove that definition, then interpret B P by P -> P. *)
Definition axioms := Build_VEnv
  (fun c => if name_eqb c nameC then Some (cSig false)
            else if name_eqb c nameB then Some bSig else None)
  (fun _ => False).

Lemma axiom_step A cv D : VDeclWF A (VDAxiom cv) D ->
  venv_add_const A (vcv_name cv) (vcv_const cv) = Some D.
Proof. inversion 1. assumption. Qed.

Lemma unfold_free c b x : constant_free x -> vunfold_const c b x = x.
Proof.
  induction x; cbn; try reflexivity; try contradiction;
    intros [l r]; now rewrite (IHx1 l), (IHx2 r).
Qed.

Lemma drop_rec {E U v W P Q} :
  vlevel_wf U v -> venv_add_induct venv_empty (decl false U v) = Some E ->
  constant_free P -> constant_free Q ->
  VIsDefEqU E W [] (VApp B P) (VApp B Q) ->
  VIsDefEqU axioms W [] (VApp B P) (VApp B Q).
Proof.
  intros hv add hp hq [T eq].
  destruct (extension VEnvWF_empty hv add) as
    [_ [[F [[M [N [b [c d]]]] [_ back]]] _]].
  pose proof (back _ _ _ _ _ eq) as translated.
  pose proof (proj1 (VDeclWF_wf (proj1 (VDeclWF_wf VEnvWF_empty b)) c)) as wn.
  pose proof (axiom_step b) as bm. cbn in bm. injection bm as <-.
  pose proof (axiom_step c) as cn. cbn in cn. injection cn as <-.
  inversion d; subst.
  match goal with
  | ty : VDefValWF _ _, ext : venv_add_const _ _ _ = Some _ |- _ =>
      pose proof (ad_forward wn ty ext translated) as out
  end.
  cbn [vunfold_const] in out. rewrite (unfold_free _ _ hp), (unfold_free _ _ hq) in out.
  eexists. exact out.
Qed.

Definition arrow := VForallE (VBVar 0) (VBVar 1).
Definition model c := if name_eqb c nameB then VLam prop arrow
  else VLam prop (VLam (VBVar 0) (VBVar 0)).

Lemma closed_model c : vclosed (model c).
Proof. unfold model. destruct (name_eqb c nameB); cbn; repeat split; lia. Qed.

Lemma arrow_ok W G :
  VHasType venv_empty W (prop :: G) arrow prop.
Proof.
  refine (@strat_prop_product _ _ _ _ _ _ VLZero I _ _); apply VDF_bvar; vlk.
Qed.

Lemma model_ok : realizes axioms venv_empty model.
Proof.
  intros c ci h. cbn [axioms venv_constants] in h.
  destruct (name_eqb c nameC) eqn:ec.
  - injection h as <-. apply name_eqb_eq in ec. subst c.
    pose proof (@VDF_bvar venv_empty 0 _ _ _ (VLookupZero prop [])) as p.
    exact (VHasType_lam (VHasType_sort venv_empty 0 [] VLZero I)
      (VDF_defeqDF (VDF_symm (VDF_beta (arrow_ok 0 [prop]) p))
        (VHasType_lam p (@VDF_bvar venv_empty 0 _ _ _ (VLookupZero (VBVar 0) [prop]))))).
  - destruct (name_eqb c nameB) eqn:eb; [|discriminate].
    injection h as <-. apply name_eqb_eq in eb. subst c.
    exact (VHasType_lam (VHasType_sort venv_empty 0 [] VLZero I) (arrow_ok 0 [])).
Qed.

Lemma model_beta {W P} : VHasType venv_empty W [] P prop ->
  VIsDefEq venv_empty W [] (VApp (model nameB) P) (VForallE P (vlift P)) prop.
Proof.
  intro p. pose proof (VDF_beta (arrow_ok W []) p) as beta.
  cbn in beta. now rewrite vliftN_zero in beta.
Qed.

(** Equality of the family on constant-free propositions reflects
    equality of those propositions in the empty theory. *)
Theorem index_cancel {E U v W P Q} :
  vlevel_wf U v -> venv_add_induct venv_empty (decl false U v) = Some E ->
  constant_free P -> constant_free Q ->
  VHasType venv_empty W [] P prop -> VHasType venv_empty W [] Q prop ->
  VIsDefEqU E W [] (VApp B P) (VApp B Q) ->
  VIsDefEqU venv_empty W [] P Q.
Proof.
  intros hv add hp hq p q eq.
  destruct (drop_rec hv add hp hq eq) as [T h].
  pose proof (@interpret_judgment _ closed_model _ _ VEnvWF_empty model_ok
    (fun df e => False_rect _ e) W [] _ _ _ h) as image.
  cbn [interpret] in image.
  rewrite (interpret_free model hp), (interpret_free model hq) in image.
  pose proof (VIsDefEq_trans_l VEnvWF_empty empty_injectivity (U:=W) (G:=[]) I
    (VDF_symm (model_beta p)) image) as l.
  pose proof (VDF_trans l (model_beta q)) as pi.
  destruct (VIsDefEqU_forallE_inv VEnvWF_empty empty_injectivity (U:=W) (G:=[]) I
    (ex_intro _ _ pi)) as [[u dom] _]. now exists (VSort u).
Qed.

(** The argument order is the same as in [direct_test]. Q is the
    supplied index, P is the field inside the major premise C P. *)
Definition sort_motive := VLam prop (VLam (VApp B (VBVar 0)) prop).
Definition id_minor := VLam prop (VBVar 0).
Definition test_head Q := VApp (VApp (VApp (VConst nameF [VLSucc VLZero]) sort_motive) id_minor) Q.
Definition test Q P := VApp (test_head Q) (VApp C P).
Definition bad := test Closed.top strat_bottom.

Lemma read_test i p Q P :
  read [] 0 i = Some Q -> read [] 0 p = Some P ->
  read [] 0 (direct_test i p) = Some (test Q P).
Proof.
  intros hi hp. cbn [direct_test call start Singleton.argument Singleton.indexed read].
  now rewrite hi, hp.
Qed.

Theorem read_bad : read [] 0 (direct_test truth bottom) = Some bad.
Proof. reflexivity. Qed.

Section Direct.
Context {E : VEnv}
  (add : venv_add_induct venv_empty (decl false 1 (VLParam 0)) = Some E).

Lemma pred_body G : VHasType E 0 (prop :: G) (VLam (VApp B (VBVar 0)) prop)
    (VForallE (VApp B (VBVar 0)) (VSort (VLSucc VLZero))).
Proof.
  pose proof (@VDF_bvar E 0 _ _ _ (VLookupZero prop G)) as p.
  exact (VHasType_lam (VHasType_app (tb (proj1 (signature add)) _) p)
    (VHasType_sort E 0 _ VLZero I)).
Qed.

Lemma typed_identity :
  VHasType E 0 [] id_minor (vinst0 (minor false) sort_motive).
Proof.
  pose proof (@VDF_bvar E 0 _ _ _ (VLookupZero prop [])) as p.
  pose proof (tc (proj1 (signature add)) p) as c.
  pose proof (VDF_appDF (VDF_beta (pred_body [prop]) p) c) as first.
  pose proof (VDF_beta (VHasType_sort E 0 _ VLZero I) c) as second.
  exact (VHasType_lam (VHasType_sort E 0 [] VLZero I)
    (VDF_defeqDF (VDF_symm (VDF_trans first second)) p)).
Qed.

Lemma typed_partial Q : VHasType E 0 [] Q prop ->
  VHasType E 0 [] (test_head Q)
    (VForallE (VApp B Q) (VApp (VApp sort_motive (vlift Q)) (VBVar 0))).
Proof.
  intro q. pose proof (@VHasType_const E 0 [] nameF (fSig false 1 (VLParam 0))
    [VLSucc VLZero] (proj2 (signature add))
    (Forall_cons (VLSucc VLZero) I (Forall_nil _)) eq_refl) as f.
  pose proof (VHasType_lam (VHasType_sort E 0 [] VLZero I) (pred_body [])) as m.
  pose proof (VHasType_app (VHasType_app (VHasType_app f m) typed_identity) q) as r.
  cbn in r. now rewrite vliftN_zero in r.
Qed.

(** Invert the final application against the independently typed partial
    call. Injectivity fixes the domain even if the derivation uses casts. *)
Lemma required_index P Q T : VHasType E 0 [] P prop -> VHasType E 0 [] Q prop ->
  VHasType E 0 [] (test Q P) T ->
  VIsDefEqU E 0 [] (VApp B P) (VApp B Q).
Proof.
  intros p q h.
  pose proof (VEnvDeclsWF_to_VEnvWF (history (le_n 1 : vlevel_wf 1 (VLParam 0)) add)) as wf.
  pose proof (indexed_injective (le_n 1 : vlevel_wf 1 (VLParam 0)) add) as inj.
  assert (wg : VCtxWF E 0 []) by exact I.
  destruct (VHasType_app_inv wf wg h) as [A [R [f a]]].
  destruct (VIsDefEqU_forallE_inv wf inj wg
    (VIsDefEq_uniqU wf inj wg f (typed_partial q))) as [[u dom] _].
  exact (VIsDefEq_uniqU wf inj wg (tc (proj1 (signature add)) p)
    (VDF_defeqDF dom a)).
Qed.

(** Over closed, pure propositions this call has some type precisely
    when the supplied index agrees with the field in the empty theory. *)
Theorem test_exact P Q : constant_free P -> constant_free Q ->
  VHasType venv_empty 0 [] P prop -> VHasType venv_empty 0 [] Q prop ->
  (VExprWF E 0 [] (test Q P) <-> VIsDefEqU venv_empty 0 [] P Q).
Proof.
  intros hp hq p q.
  assert (ord : venv_ordered venv_empty E) by
    (split; cbn; intros; [discriminate|contradiction]).
  pose proof (VEnvOrdered_preserve_VIsDefEq ord p) as ep.
  pose proof (VEnvOrdered_preserve_VIsDefEq ord q) as eq.
  split.
  - intros [T h].
    exact (index_cancel (le_n 1 : vlevel_wf 1 (VLParam 0)) add hp hq p q
      (required_index ep eq h)).
  - intro h.
    pose proof (VIsDefEqU_of_l VEnvWF_empty empty_injectivity (G:=[]) (U:=0) I h p) as pq.
    pose proof (proj1 (signature add)) as base.
    pose proof (VDF_appDF (tb base []) (VEnvOrdered_preserve_VIsDefEq ord pq)) as cast.
    eexists. exact (VHasType_app (typed_partial eq) (VDF_defeqDF cast (tc base ep))).
Qed.

Theorem bad_untypable : forall T, ~ VHasType E 0 [] bad T.
Proof.
  intros T h.
  pose proof (proj1 (test_exact (P:=strat_bottom) (Q:=Closed.top)
    ltac:(cbn; tauto) ltac:(cbn; tauto)
    (strat_bottom_typed venv_empty 0 []) (Closed.top_wf venv_empty 0 []))
    (ex_intro _ T h)) as clash.
  destruct (VIsDefEqU_forallE_inv VEnvWF_empty empty_injectivity
    (G:=[]) (U:=0) I clash) as [[u dom] _].
  exact (defeq_sort_forallE_inv empty_injectivity (G:=[]) (U:=0) I
    (ex_intro _ _ dom)).
Qed.
(** The raw comparator accepts equality here. The checked comparator
    catches the mismatch, and the declarative call has no type. *)
Theorem mismatch n :
  let t := direct_test truth bottom in
  let env := Singleton.block Singleton.Direct in
  read [] 0 t = Some bad /\
  defeq (6+n) env [] empty_context t bottom = Accept true /\
  check_defeq (6+n) env [] empty_context t bottom = Reject TypeMismatch /\
  (forall T, ~ VHasType E 0 [] bad T).
Proof.
  destruct (wrong_index (6+n)) as [_ [raw [_ checked]]].
  exact (conj read_bad (conj raw (conj checked bad_untypable))).
Qed.
End Direct.

Print Assumptions axiom_step.
Print Assumptions unfold_free.
Print Assumptions drop_rec.
Print Assumptions closed_model.
Print Assumptions arrow_ok.
Print Assumptions model_ok.
Print Assumptions model_beta.
Print Assumptions index_cancel.
Print Assumptions read_test.
Print Assumptions read_bad.
Print Assumptions pred_body.
Print Assumptions typed_identity.
Print Assumptions typed_partial.
Print Assumptions required_index.
Print Assumptions test_exact.
Print Assumptions bad_untypable.
Print Assumptions mismatch.
