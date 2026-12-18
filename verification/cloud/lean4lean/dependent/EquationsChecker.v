(** Validation of [checkedInfer]. A bad application can fail because
    no product is exposed or because the actual and expected domains
    differ. These cases use subject reduction, head exposure, uniqueness
    and product injectivity of the original LeanPort relation. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence.
From Joint Require Import NestRun NestAsSort StratDecSpec EquationsProof
  EquationsCheck Injectivity.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.
Local Abbreviation wfE := VEnvWF_empty.
Local Abbreviation injE := empty_injectivity.
Local Abbreviation ppE := (PatternParamsFor_empty injE).

Lemma lookup_run_inv {G i A} : vlookup_fn G i = Some A -> VLookup G i A.
Proof.
  unfold vlookup_fn. revert i A.
  induction G as [|T G IH]; intros [|i] A h; cbn [nth_error] in h; try discriminate.
  - injection h as <-. constructor.
  - destruct (nth_error G i) as [B|] eqn:e; [|discriminate].
    injection h as <-.
    replace (vliftN (S (S i)) 0 B) with (vlift (vliftN (S i) 0 B))
      by (unfold vlift; now rewrite vliftN_comp).
    constructor. apply IH. now rewrite e.
Qed.

Lemma expr_pi_inv {U G A B} :
  VExprWF E U G (VForallE A B) ->
  VIsType E U G A /\ VIsType E U (A :: G) B.
Proof. intros [T h]. exact (VHasType_forallE_inv wfE h). Qed.

Lemma app_head_must_pi {U G f a F n y} :
  VCtxWF E U G -> VHasType E U G f F -> headRun n F = Some y ->
  VExprWF E U G (VApp f a) -> exists A B, y = VForallE A B.
Proof.
  intros wg tf head h. destruct (VExprWF_app_inv wfE wg h) as [A [B [pf _]]].
  destruct (VIsDefEq_uniq_same wfE injE wg tf pf) as [u e].
  destruct (VIsDefEq_reduce_forallE ppE wg e) as [C [D r]].
  destruct (@headRun_sound U G n F y head) as [s w].
  exists C, D. exact (VWHRedS_empty_determ s w r (@VWHNF_forallE E U vpat_empty G C D)).
Qed.

Lemma app_domains_equal {U G f a A B T} :
  VCtxWF E U G -> VHasType E U G f (VForallE A B) ->
  VHasType E U G a T -> VExprWF E U G (VApp f a) ->
  VIsDefEqU E U G T A.
Proof.
  intros wg pf ta h. destruct (VExprWF_app_inv wfE wg h) as [C [D [qf qa]]].
  pose proof (VIsDefEq_uniqU wfE injE wg qf pf) as e.
  destruct (proj1 (VIsDefEqU_forallE_inv wfE injE wg e)) as [u d].
  exact (VIsDefEq_uniqU wfE injE wg ta (VDF_defeqDF d qa)).
Qed.

Section Validation.
Context {c : CompareFn} (correct : CompareCorrect c).

Theorem checkApplication_complete {U G f F a T} :
  VCtxWF E U G -> VHasType E U G f F -> VHasType E U G a T ->
  Decides (fun n => checkApplication c n G F T a)
    (VHasType E U G (VApp f a)) (~ VExprWF E U G (VApp f a)).
Proof.
  intros wg tf ta.
  destruct (VIsDefEq_isType wfE wg tf) as [u tF].
  destruct (type_head_run wg tF) as [i hi].
  destruct (hi i (Nat.le_refl _)) as [y run].
  assert (failure : (forall A B, y <> VForallE A B) ->
    ~ VExprWF E U G (VApp f a)).
  { intros apart h. destruct (app_head_must_pi wg tf run h) as [A [B e]].
    exact (apart _ _ e). }
  destruct y as [j|v|z us|g r|X b|A B];
    try solve [exists None, i; split; [apply failure; discriminate|
      intros n hn; unfold checkApplication; now rewrite (headRun_mono run hn)]].
  destruct (@headRun_sound U G i F _ run) as [steps _].
  pose proof (VDF_defeqDF (VWHRedS_defeq ppE wg steps tF) tf) as pf.
  destruct (VIsDefEq_isType wfE wg ta) as [v tT].
  destruct (VIsType_forallE_inv wfE (VIsDefEq_isType wfE wg pf)) as [[w tA] _].
  destruct (@correct U G T A wg (ex_intro _ _ tT) (ex_intro _ _ tA)) as [[|] [j [hc eq]]].
  - exists (Some (vinst0 B a)), (Nat.max i j). split.
    + exact (VHasType_app pf (VHasType_defeqU_r wfE injE wg (proj1 eq eq_refl) ta)).
    + intros n hn. unfold checkApplication.
      now rewrite (headRun_mono run (Nat.le_trans _ _ _ (Nat.le_max_l i j) hn)), (hc n ltac:(lia)).
  - exists None, (Nat.max i j). split.
    + intro h. discriminate (proj2 eq (app_domains_equal wg pf ta h)).
    + intros n hn. unfold checkApplication.
      now rewrite (headRun_mono run (Nat.le_trans _ _ _ (Nat.le_max_l i j) hn)), (hc n ltac:(lia)).
Qed.

Theorem checkedInfer_complete {U G x} :
  VCtxWF E U G ->
  Decides (fun n => checkedInfer c n U G x)
    (VHasType E U G x) (~ VExprWF E U G x).
Proof.
  revert G. induction x as [i|u|z us|f ih a ia|A ih b ib|A ih B ib];
    intros G wg; cbn [checkedInfer].
  - destruct (vlookup_fn G i) as [A|] eqn:e.
    + apply decides_respond. exact (VDF_bvar (lookup_run_inv e)).
    + apply decides_reject. intro h. destruct (VExprWF_bvar_inv wfE wg h) as [A ha].
      rewrite (lookup_run ha) in e. discriminate.
  - destruct (levelScoped U u) eqn:e.
    + apply decides_respond. apply VHasType_sort. now apply levelScoped_iff.
    + apply decides_reject. intros [T tx]. rewrite (proj2 (levelScoped_iff U u)
        (VIsDefEq_sort_inv_l tx)) in e. discriminate.
  - apply decides_reject. intro h. destruct (VExprWF_const_inv wfE wg h) as [ci [hc _]].
    discriminate.
  - eapply decides_continue; [exact (ih _ wg)| |].
    + intros bad h. destruct (VExprWF_app_inv wfE wg h) as [X [Y [p _]]].
      apply bad. now exists (VForallE X Y).
    + intros F tf. eapply decides_continue; [exact (ia _ wg)| |].
      * intros bad h. destruct (VExprWF_app_inv wfE wg h) as [X [Y [_ q]]].
        apply bad. now exists X.
      * intros T ta. exact (checkApplication_complete wg tf ta).
  - eapply decides_continue; [exact (ih _ wg)| |].
    + intros bad h. destruct (VExprWF_lam_inv wfE wg h) as [[u hu] _].
      apply bad. now exists (VSort u).
    + intros X tx. eapply (decides_continue
        (yes:=fun u => VHasType E U G A (VSort u)) (no:=~VIsType E U G A)).
      * exact (checkSortHead_complete_raw wg tx).
      * intros bad h. exact (bad (proj1 (VExprWF_lam_inv wfE wg h))).
      * intros u hu. eapply decides_continue; [exact (ib _ (vctx_cons wg hu))| |].
        -- intros bad h. exact (bad (proj2 (VExprWF_lam_inv wfE wg h))).
        -- intros Y ty. apply decides_respond. exact (VHasType_lam hu ty).
  - eapply decides_continue; [exact (ih _ wg)| |].
    + intros bad h. destruct (expr_pi_inv h) as [[u hu] _]. apply bad. now exists (VSort u).
    + intros X tx. eapply (decides_continue
        (yes:=fun u => VHasType E U G A (VSort u)) (no:=~VIsType E U G A)).
      * exact (checkSortHead_complete_raw wg tx).
      * intros bad h. exact (bad (proj1 (expr_pi_inv h))).
      * intros u hu. pose proof (vctx_cons wg hu) as ext.
        eapply decides_continue; [exact (ib _ ext)| |].
        -- intros bad h. destruct (expr_pi_inv h) as [_ [v hv]].
           apply bad. now exists (VSort v).
        -- intros Y ty. eapply (decides_continue
             (yes:=fun v => VHasType E U (A :: G) B (VSort v)) (no:=~VIsType E U (A :: G) B)).
           ++ exact (checkSortHead_complete_raw ext ty).
           ++ intros bad h. exact (bad (proj2 (expr_pi_inv h))).
           ++ intros v hv. apply decides_respond. exact (VHasType_forallE hu hv).
Qed.

Theorem checkedAsType_complete {U G x} :
  VCtxWF E U G ->
  Decides (fun n => checkedAsType c n U G x)
    (fun u => VHasType E U G x (VSort u)) (~ VIsType E U G x).
Proof.
  intro wg. unfold checkedAsType. eapply decides_continue.
  - exact (checkedInfer_complete wg).
  - intros bad [u h]. apply bad. now exists (VSort u).
  - intros T tx. exact (checkSortHead_complete_raw wg tx).
Qed.
End Validation.
Print Assumptions checkApplication_complete.
Print Assumptions checkedInfer_complete.
Print Assumptions checkedAsType_complete.
