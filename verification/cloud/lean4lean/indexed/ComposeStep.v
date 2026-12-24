(** Substitute the entire argument at the unique end of the word.
    The outer beta and the next delta can share a round. *)
From Stdlib Require Import List Arith Bool Lia NArith.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias SeedTower ComposeData.
From Joint Require SeedInstall SpineInfer.

From Joint Require Import ComposeTable ArrowMachine.
From Joint Require PolicyHead PolicyCore PolicyLocal SeedStep ReferenceWhnf.

Definition start a (p:bool) x := if p then EApp (value a []) x else x.
Definition enter (p:bool) f := if p then 2<=?f else 1<=?f.
Lemma subst w t : instantiate_many (calls w (EBVar 0)) [t]=calls w t.
Proof.
  induction w as [|i u ih];[reflexivity|].
  exact (f_equal (call i) ih).
Qed.
Lemma beta a w t : core_beta (value a w) [t]=calls w t.
Proof.
  change (core_beta_collect (calls w (EBVar 0)) [] [t]=calls w t).
  pose proof (subst w t) as yes. destruct (calls w (EBVar 0));exact yes.
Qed.
Lemma hook j t : core_reduce_native (call j t)=Accept None.
Proof. destruct t;reflexivity. Qed.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context) (a:Arrows.tree) (f:nat).
Local Abbreviation step := (PolicyLocal.step mode env ps g f).
Local Abbreviation run m := (run_whnf_rounds m step).

Lemma after w t : step (EApp (value a w) t)=step (start a true (calls w t)).
Proof.
  unfold PolicyLocal.step,whnf_round_step.
  assert (eq:whnf_core_step (checker_mode mode f env ps) f env ps false g (EApp (value a w) t)=
    whnf_core_step (checker_mode mode f env ps) f env ps false g (start a true (calls w t))).
  { destruct f as [|n];[reflexivity|].
    change (whnf_core_method (checker_mode mode (S n) env ps) false g (core_beta (value a w) [t])=
            whnf_core_method (checker_mode mode (S n) env ps) false g (calls w t)).
    now rewrite beta. }
  now rewrite eq.
Qed.

Lemma first i w t p : find_decl (index i) env=Some (node a i w) ->
  step (start a p (call i t))=
    if enter p f then Accept (WhnfContinue (EApp (value a w) t)) else Decline OutOfFuel.
Proof.
  intro hit. destruct f as [|n];[destruct p;reflexivity|].
  pose proof (@PolicyHead.call env (index i) exposed _ (value a w) hit mode n ps g t (hook i t)) as one.
  destruct p;[|exact one]. destruct n as [|n];[reflexivity|].
  unfold PolicyLocal.step,whnf_round_step in *.
  change (whnf_core_step _ _ _ _ _ _ (start _ _ _)) with
    (whnf_core_step (checker_mode mode (S n) env ps) (S n) env ps false g (call i t)).
  unfold call. rewrite (@PolicyHead.rebuilt env _ _ _ _ hit mode n ps false g _).
  rewrite (@PolicyHead.rebuilt env _ _ _ _ hit mode (S n) ps false g _) in one. exact one.
Qed.

Fixpoint skip d p m t : result expr :=
  match d with
  | 0=>run m (start a p t)
  | S k=>match m with
    | 0=>Decline OutOfFuel
    | S j=>if enter p f then skip k true j t else Decline OutOfFuel
    end
  end.
Definition leads x d t := forall p m, run m (start a p x)=skip d p m t.

Lemma compose x d t e y : leads x d t -> leads t e y -> leads x (d+e) y.
Proof.
  intros hx ht p m. rewrite hx. clear hx. induction d in m,p|-*;[apply ht|].
  destruct m;[reflexivity|]. cbn [skip Nat.add]. destruct (enter p f);auto.
Qed.

Lemma expand i w t d : find_decl (index i) env=Some (node a i w) ->
  leads (calls w t) d t -> leads (call i t) (S d) t.
Proof.
  intros hit rest p [|m];[reflexivity|].
  cbn [run_whnf_rounds]. rewrite (@first i w t p hit).
  cbn [skip]. destruct (enter p f);[|reflexivity].
  change (run m (EApp (value a w) t)=skip d true m t). rewrite <-rest.
  destruct m;[reflexivity|]. cbn [run_whnf_rounds]. now rewrite after.
Qed.
End Run.

Print Assumptions subst.
Print Assumptions beta.
Print Assumptions hook.
Print Assumptions after.
Print Assumptions first.
Print Assumptions compose.
Print Assumptions expand.
