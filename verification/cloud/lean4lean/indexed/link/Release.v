(** Transfer the direct forwarding phase to the arbitrary labelled
    lambda machine. Only the names actually inspected must forward.
    Their domains, types, binder annotations and hints may differ. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy WhnfPolicy SemanticModel.
From Joint Require Import Arrows Universal WeakHead LabelledProgram ArrowReader
  ArrowMachine BottomView PrefixMatchAlias SeedTower ComposeData.
From Joint Require ComposeImage ComposeStep PolicyLocal PolicyImage PolicyTrace.
From Front Require Import HeadScan HeadStep HeadPath.
From Front Require HeadExact HeadResult HeadDecide HeadDecision.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma local_safe g x : program g x -> safe x.
Proof. intros (k & p & t & slots & sc & ->) n. destruct t;reflexivity. Qed.

Section Local.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context) (x:expr).
Hypothesis pg:program g x.
Local Abbreviation run f m := (run_whnf_rounds m (HeadStep.step mode env ps g f)).
Local Abbreviation a := (Arrows.leaf 0).

Lemma pending f p m : run f m (start p x)=
  run f m (ComposeStep.start a p x).
Proof.
  destruct p;[|reflexivity]. destruct m as [|m];[reflexivity|].
  transitivity (core f env ps g x);[|symmetry;exact (@ComposeImage.local mode env ps g a x m f true pg)].
  destruct f;[reflexivity|]. apply PolicyLocal.finish;[assumption|reflexivity].
Qed.

Lemma peel w ds : path env w ds [] ->
  forall f m p,run f m (start p (wrap w x))=
    ComposeStep.skip mode env ps g a f (length ds) p m x.
Proof.
  intro steps. remember (@nil name) as r in steps.
  induction steps as [v|n t u ds r hit sub ih].
  - subst v. intros. apply pending.
  - intros f [|m] p;[reflexivity|].
    destruct (@link env n u hit) as (i & ty & h & j & b & dom & row).
    change (wrap (n::t) x) with (call n (wrap t x)).
    cbn [run_whnf_rounds length ComposeStep.skip].
    rewrite (@first mode env ps g n i ty h _ row f p _ (safe_tail t (local_safe pg))).
    change (ComposeStep.enter p f) with (enter p f).
    destruct (enter p f);[|reflexivity]. cbn [Syntax.bind].
    rewrite (@HeadExact.beta_rounds mode env ps g f m j b dom u (wrap t x)),<-join.
    now apply ih.
Qed.

Theorem release w ds : path env w ds [] ->
  forall m f,run f m (wrap w x)=ComposeImage.answer env ps g x (length ds) m f.
Proof.
  intros route m f. rewrite <-(@ComposeImage.skipped mode env ps g a x m f (length ds) pg).
  exact (@peel w ds route f m false).
Qed.

Theorem method w ds : HeadDecide.decide env w=Some (ds,[]) ->
  forall f,whnf_method (checker_mode mode (S f) env ps) g (wrap w x)=
    ComposeImage.answer env ps g x (length ds) (whnf_round_limit mode) f.
Proof.
  rewrite HeadDecision.finite_iff. intros [route _] f.
  exact (@release w ds route _ f).
Qed.
End Local.

Section Public.
Variables (env:environment) (w ds ps:list name) (g:context) (x:expr).
Hypotheses (route:HeadDecide.decide env w=Some (ds,[]))
  (pg:program g x) (ok:core_supported env x=true).

Theorem public f : whnf (S f) env ps g (wrap w x)=
  ComposeImage.answer env ps g x (length ds) normal_whnf_rounds f.
Proof.
  unfold whnf. rewrite HeadExact.supported,ok.
  exact (@method NormalReduction env ps g x pg w ds route f).
Qed.

Theorem image y :
  (exists f,whnf f env ps g (wrap w x)=Accept y) <->
    length ds<normal_whnf_rounds /\ PolicyImage.image x y.
Proof.
  split.
  - intros [[|f] yes];[discriminate|]. rewrite public in yes.
    unfold ComposeImage.answer in yes.
    destruct (_ && _) eqn:en;[|discriminate]. apply andb_true_iff in en as [_ lt].
    split;[now apply Nat.ltb_lt|exact (PolicyImage.sound pg yes)].
  - intros [fits [path normal]]. destruct (count_path path) as [n steps].
    exists (S (n+2)). rewrite public. unfold ComposeImage.answer.
    assert (cheap:ComposeImage.need (length ds)<=n+2).
    { destruct (length ds) as [|[|d]];cbn [ComposeImage.need];lia. }
    rewrite (proj2 (Nat.leb_le _ _) cheap),(proj2 (Nat.ltb_lt _ _) fits).
    apply (core_complete _ _ pg steps normal). destruct (length ds);lia.
Qed.
End Public.

Theorem halts env w ds ps g p t :
  HeadDecide.decide env w=Some (ds,[]) -> program g (emit p t) ->
  core_supported env (emit p t)=true ->
  ((exists f y,whnf f env ps g (wrap w (emit p t))=Accept y) <->
    length ds<normal_whnf_rounds /\ wh_halts (forget t)).
Proof.
  intros route pg ok. rewrite <-(@PolicyTrace.reaches p t). split.
  - intros (f & y & hit).
    destruct (proj1 (@image env w ds ps g _ route pg ok y) (ex_intro _ f hit)) as [fits img].
    split;[assumption|now exists y].
  - intros [fits [y hit]]. destruct (proj2 (@image env w ds ps g _ route pg ok y)
      (conj fits hit)) as [f yes]. now exists f,y.
Qed.

Print Assumptions local_safe.
Print Assumptions pending.
Print Assumptions peel.
Print Assumptions release.
Print Assumptions method.
Print Assumptions public.
Print Assumptions image.
Print Assumptions halts.
