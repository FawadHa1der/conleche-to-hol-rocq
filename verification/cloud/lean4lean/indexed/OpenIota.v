(** Recover the index from an equality of families in an open
    telescope. The comparison takes place in the empty theory with
    exactly the same telescope, including dependencies. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import WeakHead PureMoreTransport IndexedDecl IndexedHistory
  IndexedExtension IndexMismatch Interpret Conservative Injectivity IndexedErase
  TypedIota TypedIotaExact.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma pure_telescope {E F} (inc : PureInclusion E F) {W G} :
  Forall constant_free G -> VCtxWF E W G -> VCtxWF F W G.
Proof.
  induction 1 as [|A G a g ih]; [exact (fun _ => I)|].
  intros [ctx [u t]]. exact (vctx_cons (ih ctx) (inc W G A A (VSort u) g a a I t)).
Qed.

Lemma unfold_telescope c b G :
  Forall constant_free G -> map (vunfold_const c b) G = G.
Proof.
  induction 1; [reflexivity|]. cbn. now rewrite (unfold_free c b H), IHForall.
Qed.

Lemma remove_rec {E U v W G P Q} :
  vlevel_wf U v -> venv_add_induct venv_empty (decl false U v) = Some E ->
  Forall constant_free G -> constant_free P -> constant_free Q ->
  VIsDefEqU E W G (VApp B P) (VApp B Q) ->
  VIsDefEqU axioms W G (VApp B P) (VApp B Q).
Proof.
  intros hv add hg hp hq [T eq].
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
  rewrite (unfold_telescope _ _ hg) in out.
  cbn [vunfold_const] in out. rewrite (unfold_free _ _ hp), (unfold_free _ _ hq) in out.
  eexists. exact out.
Qed.

Lemma expose {W G P T} :
  VCtxWF venv_empty W G ->
  VHasType venv_empty W G (VApp (model nameB) P) T ->
  VIsDefEq venv_empty W G (VApp (model nameB) P) (VForallE P (vlift P)) prop.
Proof.
  intros wg app.
  pose proof (VHasType_lam (VHasType_sort _ _ _ VLZero I) (arrow_ok W G)) as fn.
  pose proof (proj1 (argument VEnvWF_empty empty_injectivity wg fn app)) as p.
  pose proof (VDF_beta (arrow_ok W G) p) as beta.
  cbn in beta. now rewrite vliftN_zero in beta.
Qed.

Theorem cancel {E U v W G P Q} :
  vlevel_wf U v -> venv_add_induct venv_empty (decl false U v) = Some E ->
  Forall constant_free G -> VCtxWF E W G -> constant_free P -> constant_free Q ->
  VIsDefEqU E W G (VApp B P) (VApp B Q) ->
  VIsDefEqU venv_empty W G P Q.
Proof.
  intros hv add hg wg hp hq eq.
  pose proof (pure_telescope (indexed_pure hv add) hg wg) as ctx.
  destruct (remove_rec hv add hg hp hq eq) as [T h].
  pose proof (@interpret_judgment _ closed_model _ _ VEnvWF_empty model_ok
    (fun df e => False_rect _ e) W G _ _ _ h) as image.
  cbn [interpret] in image.
  rewrite (interpret_ctx_free model hg), (interpret_free model hp),
    (interpret_free model hq) in image.
  pose proof (VIsDefEq_trans_l VEnvWF_empty empty_injectivity ctx
    (VDF_symm (expose ctx (VIsDefEq_refl_l image))) image) as l.
  pose proof (VDF_trans l (expose ctx (VIsDefEq_refl_r image))) as pi.
  destruct (VIsDefEqU_forallE_inv VEnvWF_empty empty_injectivity ctx
    (ex_intro _ _ pi)) as [[u dom] _]. now exists (VSort u).
Qed.

Print Assumptions pure_telescope.
Print Assumptions unfold_telescope.
Print Assumptions remove_rec.
Print Assumptions expose.
Print Assumptions cancel.
