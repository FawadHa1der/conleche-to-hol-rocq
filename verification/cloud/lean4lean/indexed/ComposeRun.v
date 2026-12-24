(** One summary per declaration works for every use, at all
    budgets. It is independent of the argument at the last site. *)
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

From Joint Require Import ComposeStep.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context) (a:Arrows.tree) (f:nat).
Local Abbreviation step := (PolicyLocal.step mode env ps g f).
Local Abbreviation run m := (run_whnf_rounds m step).

Definition works (ds:list nat) := forall i,i<length ds -> forall x,
  leads mode env ps g a f (call i x) (nth i ds 0) x.

Lemma word_cost ds w x : works ds -> below (length ds) w ->
  leads mode env ps g a f (calls w x) (pay ds w) x.
Proof.
  intros ok valid. induction valid as [|i w lt _ ih];[intros p m;reflexivity|].
  exact (ComposeStep.compose (ok i lt (calls w x)) ih).
Qed.

Lemma prefix gs : valid gs ->
  (forall i w,i<length gs -> find_decl (index i) (table a gs)=Some (node a i w) ->
    find_decl (index i) env=Some (node a i w)) ->
  works (scores gs).
Proof.
  induction gs as [|w xs ih];intros good extend.
  - intros i lt. inversion lt.
  - destruct good as [small good].
    assert (old:works (scores xs)).
    { apply ih;[assumption|]. intros i u lt one. apply extend;[cbn;lia|now rewrite prior by assumption]. }
    intros i lt x. rewrite scores_length in lt. cbn [length] in lt.
    cbn [scores].
    destruct (Nat.eq_dec i (length xs)) as [->|earlier].
    + rewrite app_nth2,scores_length,Nat.sub_diag by (rewrite scores_length;lia).
      apply (@expand mode env ps g a f (length xs) w x (pay (scores xs) w)).
      * apply extend;[exact lt|]. change ((if name_eqb (index (length xs)) (index (length xs))
          then Some (node a (length xs) w) else find_decl (index (length xs)) (table a xs))=
          Some (node a (length xs) w)).
        now rewrite name_eqb_refl.
      * apply word_cost;[exact old|now rewrite scores_length].
    + rewrite app_nth1 by (rewrite scores_length;lia). apply old. rewrite scores_length;lia.
Qed.
End Run.

Theorem simulate mode ps g a f gs w x : valid gs -> below (length gs) w ->
  leads mode (table a gs) ps g a f (calls w x) (pay (scores gs) w) x.
Proof.
  intros ok vis. apply word_cost;[apply prefix;auto|now rewrite scores_length].
Qed.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context) (a:Arrows.tree) (f:nat).
Local Abbreviation step := (PolicyLocal.step mode env ps g f).
Local Abbreviation run m := (run_whnf_rounds m step).

Lemma enough d m t : 2<=f ->
  skip mode env ps g a f d true m t =
  if d<?m then run (m-d) (start a true t) else Decline OutOfFuel.
Proof.
  intro le. induction d as [|d ih] in m|-*;destruct m as [|m];try reflexivity.
  cbn [skip enter]. rewrite (proj2 (Nat.leb_le _ _) le). exact (ih m).
Qed.
Lemma exact k m t :
  skip mode env ps g a f (S k) false m t =
    if ((match k with 0=>1 | S _=>2 end)<=?f) && (S k<?m)
    then run (m-S k) (start a true t) else Decline OutOfFuel.
Proof.
  destruct m as [|m];[now rewrite andb_false_r|].
  destruct k as [|k].
  - destruct f,m;reflexivity.
  - pose proof (@enough (S k) m t) as good.
    destruct f as [|[|n]];[reflexivity|destruct m;reflexivity|].
    exact (good ltac:(lia)).
Qed.
End Run.

Print Assumptions word_cost.
Print Assumptions prefix.
Print Assumptions simulate.
Print Assumptions enough.
Print Assumptions exact.
