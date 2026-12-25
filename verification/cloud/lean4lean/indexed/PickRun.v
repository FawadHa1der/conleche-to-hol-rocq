(** A native hook fires only on a bare constant argument. For every
    local lambda program this proves safety even if a selected name is
    itself a callback. For more general tails an exclusion on the
    dictionary suffices. *)
From Stdlib Require Import List Arith Bool Lia NArith.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias SeedTower ComposeData.
From Joint Require SeedInstall SpineInfer.

From Joint Require Import PickTable ArrowMachine.
From Joint Require PolicyHead PolicyCore PolicyLocal SeedStep ReferenceWhnf.

From Joint Require Import ComposeStep ComposeRun ComposeImage.
From Joint Require PickRead.
Section Names.
Variable ns:list name.
Definition safe x := forall i,
  core_reduce_native (call ns i x)=Accept None.
Lemma outer w x : safe x -> safe (calls ns w x).
Proof. destruct w;[trivial|intros _ i;reflexivity]. Qed.
Lemma local g x : program g x -> safe x.
Proof. intros (k & p & t & slots & sc & ->) i. destruct t;reflexivity. Qed.
Definition quiet n := (name_eqb n core_reduce_bool_name || name_eqb n core_reduce_nat_name)=false.
Lemma unrestricted x : Forall quiet ns -> safe x.
Proof.
  intros ok i. assert (eq:quiet (at_name ns i)).
  { unfold at_name. destruct (Nat.lt_ge_cases i (length ns)) as [lt|ge].
    - apply (proj1 (Forall_forall _ _) ok). apply nth_In;assumption.
    - rewrite nth_overflow by assumption. reflexivity. }
  destruct x;try reflexivity. unfold call,core_reduce_native. now rewrite eq.
Qed.
Lemma subst w t : instantiate_many (calls ns w (EBVar 0)) [t]=calls ns w t.
Proof.
  induction w as [|i u ih];[reflexivity|].
  exact (f_equal (call ns i) ih).
Qed.
Lemma beta a w t : core_beta (value ns a w) [t]=calls ns w t.
Proof.
  change (core_beta_collect (calls ns w (EBVar 0)) [] [t]=calls ns w t).
  pose proof (subst w t) as yes. destruct (calls ns w (EBVar 0));exact yes.
Qed.
Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context) (a:Arrows.tree) (f:nat).
Local Abbreviation step := (PolicyLocal.step mode env ps g f).
Local Abbreviation run m := (run_whnf_rounds m step).

Lemma after w t : step (EApp (value ns a w) t)=step (start a true (calls ns w t)).
Proof.
  unfold PolicyLocal.step,whnf_round_step.
  assert (eq:whnf_core_step (checker_mode mode f env ps) f env ps false g (EApp (value ns a w) t)=
    whnf_core_step (checker_mode mode f env ps) f env ps false g (start a true (calls ns w t))).
  { destruct f as [|n];[reflexivity|].
    change (whnf_core_method (checker_mode mode (S n) env ps) false g (core_beta (value ns a w) [t])=
            whnf_core_method (checker_mode mode (S n) env ps) false g (calls ns w t)).
    now rewrite beta. }
  now rewrite eq.
Qed.

Lemma first i w t p : safe t -> find_decl (at_name ns i) env=Some (node ns a i w) ->
  step (start a p (call ns i t))=
    if enter p f then Accept (WhnfContinue (EApp (value ns a w) t)) else Decline OutOfFuel.
Proof.
  intros no hit. destruct f as [|n];[destruct p;reflexivity|].
  pose proof (@PolicyHead.call env (at_name ns i) exposed _ (value ns a w) hit mode n ps g t (no i)) as one.
  destruct p;[|exact one]. destruct n as [|n];[reflexivity|].
  unfold PolicyLocal.step,whnf_round_step in *.
  change (whnf_core_step _ _ _ _ _ _ (start _ _ _)) with
    (whnf_core_step (checker_mode mode (S n) env ps) (S n) env ps false g (call ns i t)).
  unfold call. rewrite (@PolicyHead.rebuilt env _ _ _ _ hit mode n ps false g _).
  rewrite (@PolicyHead.rebuilt env _ _ _ _ hit mode (S n) ps false g _) in one. exact one.
Qed.

Lemma expand i w t d : safe t -> find_decl (at_name ns i) env=Some (node ns a i w) ->
  leads mode env ps g a f (calls ns w t) d t -> leads mode env ps g a f (call ns i t) (S d) t.
Proof.
  intros no hit rest p [|m];[reflexivity|].
  cbn [run_whnf_rounds]. rewrite (@first i w t p no hit).
  cbn [skip]. destruct (enter p f);[|reflexivity].
  change (run m (EApp (value ns a w) t)=skip mode env ps g a f d true m t). rewrite <-rest.
  destruct m;[reflexivity|]. cbn [run_whnf_rounds]. now rewrite after.
Qed.

Definition works (ds:list nat) := forall i,i<length ds -> forall x, safe x ->
  leads mode env ps g a f (call ns i x) (nth i ds 0) x.

Lemma word_cost ds w x : works ds -> below (length ds) w -> safe x ->
  leads mode env ps g a f (calls ns w x) (pay ds w) x.
Proof.
  intros ok valid no. induction valid as [|i w lt _ ih];[intros p m;reflexivity|].
  exact (ComposeStep.compose (ok i lt _ (outer w no)) ih).
Qed.

Lemma prefix gs : valid gs -> PickRead.visible ns a env gs -> works (scores gs).
Proof.
  induction gs as [|w xs ih];intros good see.
  - intros i lt. inversion lt.
  - destruct good as [small good],see as [old hit]. specialize (ih good old).
    intros i lt x no. rewrite scores_length in lt. cbn [length] in lt. cbn [scores].
    destruct (Nat.eq_dec i (length xs)) as [->|earlier].
    + rewrite app_nth2,scores_length,Nat.sub_diag by (rewrite scores_length;lia).
      apply (@expand (length xs) w x (pay (scores xs) w) no hit).
      apply word_cost;[exact ih|now rewrite scores_length|assumption].
    + rewrite app_nth1 by (rewrite scores_length;lia). apply ih;[rewrite scores_length;lia|assumption].
Qed.
End Run.
End Names.
From Joint Require Import Universal WeakHead LabelledProgram ArrowReader.
From Joint Require PolicyImage PolicyTrace BottomRawInfer SeedCost SeedImage.

Lemma supported ns env w t : core_supported env (calls ns w (body t))=true.
Proof. induction w;[apply BottomRawInfer.support|exact IHw]. Qed.

Section Slice.
Variables (ns:list name) (a:Arrows.tree) (env:environment) (gs:graph).
Hypothesis parse:PickRead.accept ns a env=Some gs.

Lemma steps mode ps g f w x : safe ns x -> below (length gs) w ->
  leads mode env ps g a f (calls ns w x) (pay (scores gs) w) x.
Proof.
  intros no vis. destruct (proj1 (@PickRead.slice ns a env gs) parse) as (_ & _ & ok & found).
  apply word_cost;[now apply prefix|now rewrite scores_length|exact no].
Qed.

Theorem method mode ps g w x f :
   below (length gs) w -> program g x ->
  whnf_method (checker_mode mode (S f) env ps) g (calls ns w x)=
    answer env ps g x (pay (scores gs) w) (whnf_round_limit mode) f.
Proof.
  intros vis pg.
  exact (eq_trans (@steps mode ps g f w x (local ns pg) vis false (whnf_round_limit mode))
    (@skipped mode _ ps g a _ _ f _ pg)).
Qed.
Theorem public ps g w t f :
   below (length gs) w -> program g (body t) ->
  whnf (S f) env ps g (calls ns w (body t))=
    answer env ps g (body t) (pay (scores gs) w) normal_whnf_rounds f.
Proof.
  intros vis pg. unfold whnf. rewrite supported.
  exact (@method NormalReduction ps g w _ f vis pg).
Qed.

Theorem image mode ps g w x y :
   below (length gs) w -> program g x ->
  (returns mode env ps g (calls ns w x) y <->
   room mode gs w /\ PolicyImage.image x y).
Proof.
  intros vis pg. unfold room. split.
  - intros [[|f] eq];[discriminate|]. rewrite (@method mode ps g _ _ f vis pg) in eq.
    unfold answer in eq. destruct ((_<=?_) && (_<?_)) eqn:e;[|discriminate].
    apply andb_true_iff in e as [_ r]. split;[now apply Nat.ltb_lt|].
    exact (PolicyImage.sound pg eq).
  - intros [fits [path normal]].
    destruct (count_path path) as [n steps]. exists (S (n+2)).
    rewrite (@method mode ps g _ _ _ vis pg).
    assert (enough:need (pay (scores gs) w)<=n+2)
      by (destruct (pay (scores gs) w) as [|[|d]];cbn [need];lia).
    unfold answer. rewrite (proj2 (Nat.leb_le _ _) enough),(proj2 (Nat.ltb_lt _ _) fits).
    apply (core_complete _ _ pg steps normal). destruct (pay (scores gs) w);lia.
Qed.

Theorem halts mode ps g w t :
   below (length gs) w -> program g (body t) ->
  ((exists y,returns mode env ps g (calls ns w (body t)) y) <->
   room mode gs w /\ WeakHead.wh_halts (forget t)).
Proof.
  intros vis pg.
  pose proof (@PolicyTrace.reaches BottomWorld.bottom t) as eq. unfold body in *.
  rewrite <-eq. split.
  - intros [y ret]. apply (@image mode ps g _ _ y vis pg) in ret.
    split;[tauto|exists y;tauto].
  - intros [fits [y hit]]. exists y. apply (@image mode ps g _ _ y vis pg). auto.
Qed.

End Slice.

Print Assumptions outer.
Print Assumptions local.
Print Assumptions unrestricted.
Print Assumptions subst.
Print Assumptions beta.
Print Assumptions after.
Print Assumptions first.
Print Assumptions expand.
Print Assumptions word_cost.
Print Assumptions prefix.
Print Assumptions supported.
Print Assumptions steps.
Print Assumptions method.
Print Assumptions public.
Print Assumptions image.
Print Assumptions halts.
