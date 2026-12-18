(** The shared call really receives the required telescope. Establish
    the hash-cons and context invariants of VerifyCachedCore at entry,
    and exhibit the executable states reached from empty tables. *)
From Stdlib Require Import List PArith.BinPos.
From LeanPort Require Import Syntax Checker FuelConfig CachedChecker
  VerifyExpr VerifyCachedCore DagScope.
From Joint Require Import EquationsDecision EquationsBatch EquationsOrdinary
  EquationsTower EquationsGap EquationsRendering EquationsSharing Injectivity.
Import ListNotations Batch Ordinary Sharing.
Set Implicit Arguments.
Unset Strict Implicit.

Module SharedState.
Local Abbreviation E := venv_empty.
Local Abbreviation lookup := (fun x => find_decl x []).
Definition safe := CStateSound [] E [] lookup false false false.
Definition telescope k := push_binding empty_context (Batch.endo (P k)) None.

Lemma prefix k :
  exists L, VTrCtx [] E [] (telescope k) L.
Proof.
  destruct (proj1 (Gap.inference k)) as [w _].
  pose proof (@Rendering.print_context [Tower.endo (Tower.term k)] w) as ctx.
  exists (Rendering.locals [Tower.endo (Tower.term k)]).
  unfold telescope, Batch.endo, P.
  cbn [Rendering.renderContext] in ctx.
  unfold Tower.endo, vlift in ctx. cbn [render] in ctx. rewrite lift_render. exact ctx.
Qed.

Lemma cons_alpha {g h x y} :
  ctx_alpha_eq g h -> expr_eqb x y = true ->
  ctx_alpha_eq (push_binding g x None) (push_binding h y None).
Proof.
  intros [bs [fg fh]] eq. split; [|now split].
  constructor; [|exact bs]. unfold binding_alpha_eqb. cbn [binding_type]. now rewrite eq.
Qed.

Lemma arr_alpha {e k} :
  expr_eqb (c_erase e) (P k) = true ->
  expr_eqb (c_erase (arr e)) (Batch.endo (P k)) = true.
Proof.
  intro eq. unfold Batch.endo. rewrite lift_P.
  change ((expr_eqb (c_erase e) (P k) && expr_eqb (c_erase e) (P k))%bool = true).
  now rewrite eq.
Qed.

Lemma build {g h L a c st t y} :
  safe a c st -> c_ctx_wf [] E [] a c g -> ctx_alpha_eq (c_ctx_erase g) h ->
  c_wf a t -> expr_eqb (c_erase t) y = true ->
  VTrCtx [] E [] (push_binding h y None) L ->
  fresh st ->
  exists g' a' c' st',
    c_push_binding g t None st = (Accept g', st') /\
    safe a' c' st' /\ c_ctx_wf [] E [] a' c' g' /\
    ctx_alpha_eq (c_ctx_erase g') (push_binding h y None) /\
    amap_extends a a' /\ fresh st'.
Proof.
  intros ss wg ah wt ty ok init.
  pose proof (cons_alpha ah ty) as next.
  pose proof (VTrCtx_alpha_eq (ctx_alpha_eq_sym next) ok) as tr.
  pose proof (@c_push_binding_sound [] E [] lookup false false false a c st g t None
    ss wg wt I (ex_intro _ L tr)) as cert.
  destruct (hc_intern t (cs_hc st)) as [[t' j] hc'] eqn:hin.
  destruct (@push_run g t st _ _ _ init hin) as [g' [st' [run [_ fr]]]].
  rewrite run in cert.
  destruct cert as [gb [a' [c' [e [ext [_ [ss' [wg' ag]]]]]]]].
  injection e as ->. exists gb, a', c', st'. split; [exact run|].
  split; [exact ss'|]. split; [exact wg'|].
  split; [exact (ctx_alpha_eq_trans ag next)|now split].
Qed.

Definition prepared k (g : c_context) (st : checker_state) :=
  let '(e, _, hc) := hc_intern (c_of_expr false false (P k)) empty_hc_store in
  (g1 <-- c_push_binding empty_c_context (arr e) None ;;
   c_push_binding g1 e None) (initial_checker_state hc) = (Accept g, st).

Lemma prepared_result {k g st} :
  prepared k g st ->
  checkOpen (P k) =
  bind (fst (cm_infer kernel g cachedCall st)) (fun t => Accept (c_erase t)).
Proof.
  unfold prepared, checkOpen.
  destruct (hc_intern _ _) as [[e i] hc].
  unfold c_bind. destruct (c_push_binding _ _ _ _) as [[g1| |] st1];
    try discriminate.
  destruct (c_push_binding _ _ _ _) as [[g2| |] st2]; try discriminate.
  now intros [= -> ->].
Qed.

Theorem certified_entry k :
  exists g st a c, prepared k g st /\
    safe a c st /\ c_ctx_wf [] E [] a c g /\
    ctx_alpha_eq (c_ctx_erase g) (setup k) /\
    VTrCtx [] E [] (c_ctx_erase g) (Gap.inputs k).
Proof.
  destruct (c_of_expr_wf false false (fun _ => None) (P k)) as [wf erased].
  pose proof (hc_intern_sound hc_wf_empty wf) as sound.
  unfold prepared. destruct (hc_intern _ _) as [[e i] hc].
  destruct sound as [a [x [_ [hwh [_ [_ [eq [_ wf']]]]]]]].
  rewrite erased in eq.
  pose proof (@initial_checker_state_sound [] E [] lookup false false false a hc
    (VEnvSound_empty empty_injectivity) (fun _ => eq_refl) eq_refl eq_refl eq_refl hwh) as init.
  pose proof (@c_ctx_wf_empty [] E [] a cmap_init eq_refl) as base.
  destruct (prefix k) as [L tr].
  destruct (build init base (@ctx_alpha_eq_refl empty_context eq_refl)
    (c_wf_mk_cpi NameAnon BDefault wf' wf') (arr_alpha eq) tr eq_refl) as
    [g1 [a1 [c1 [st1 [r1 [ok1 [wg1 [ah1 [ext1 fr1]]]]]]]]].
  pose proof (proj1 (Gap.translate k)) as ctx.
  destruct (build ok1 wg1 ah1 (c_wf_mono ext1 wf') eq ctx fr1)
    as [g [a2 [c [st [r2 [ss [wg [ah _]]]]]]]].
  exists g,st,a2,c. split; [unfold c_bind, arr; rewrite r1; exact r2|].
  exact (conj ss (conj wg (conj ah (VTrCtx_alpha_eq (ctx_alpha_eq_sym ah) ctx)))).
Qed.

Theorem certified_open_inference k :
  exists g st a c ce,
    prepared k g st /\ safe a c st /\ c_ctx_wf [] E [] a c g /\
    VTrCtx [] E [] (c_ctx_erase g) (Gap.inputs k) /\
    fst (cm_infer kernel g cachedCall st) = Accept ce /\
    VTrTyping [] E [] (Gap.inputs k) Call (c_erase ce) Gap.call (Tower.term k).
Proof.
  destruct (certified_entry k) as [g [st [a [c [entry [ok [wg [_ ctx]]]]]]]].
  destruct (checkOpen_correct (scoped_P k)) as [t [run eq]].
  rewrite (prepared_result entry) in run.
  destruct (fst (cm_infer kernel g cachedCall st)) as [ce| |] eqn:answer; try discriminate.
  injection run as <-.
  destruct (proj2 (Gap.translate k)) as [tx [ty has]].
  exists g, st, a, c, ce.
  exact (conj entry (conj ok (conj wg (conj ctx (conj answer
    (conj tx (conj (VTrExpr_expr_eqb_transfer (expr_eqb_sym eq) ty) has))))))).
Qed.

Print Assumptions certified_entry.
Print Assumptions certified_open_inference.
End SharedState.
