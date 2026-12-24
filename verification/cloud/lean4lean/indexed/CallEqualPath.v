(** No extra fuel is needed at an application endpoint. The
    lambda-recursive case of the via relation is then impossible.
    For two local endpoints the one-unit bound still applies even
    if the intermediate expressions contain global calls. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require Import PrefixMatchAlias.
From Joint Require ReferenceInfer ReferencePublic BottomRaw BottomRawInfer BottomCompare
  CrossBase ShapeBase AtomView BottomSelfRaw BottomCheck BottomInfer AtomCost BottomCost.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import AtomCost BottomCost.
From Joint Require CallEqualRaw AtomProof.
From Joint Require Import ReferencePublic.

From Joint Require CallEqualCost BottomRawChain BottomRawChecked BottomRawBound.
From LeanPort Require Import SemanticModel.
From Joint Require Import CallEqualEdge.

Lemma reverse a f t u : BottomRawChain.via a f t u -> BottomRawChain.via a f u t.
Proof.
  revert f t u. induction a as [i|x _ y ih];intros f t u.
  all: intro run;apply BottomRawChain.open_via in run;apply BottomRawChain.open_via;revert run.
  all: intros [fast|[[-> ok]|rec]];[now left|now right;left|right;right].
  - contradiction.
  - destruct t,u;try contradiction. destruct rec as [min [dom rest]].
    split;[exact min|]. split;[exact dom|]. now apply ih.
Qed.

Lemma more a f t u : BottomRawChain.via a f t u -> BottomRawChain.via a (S f) t u.
Proof.
  revert f t u. induction a as [i|x _ y ih];intros f t u.
  all: intro run;apply BottomRawChain.open_via in run;apply BottomRawChain.open_via;revert run.
  all: intros [fast|[[-> ok]|rec]];[left;lia|right;left;intuition lia|right;right].
  - contradiction.
  - destruct t,u;try contradiction. destruct rec as [min [dom rest]].
    split;[lia|]. split;[lia|]. replace (S f-1) with (S (f-1)) by lia. now apply ih.
Qed.

Definition application t := exists x y, t=EApp x y.

Section Ambient.
Variable env:environment.
Variable G:list Arrows.tree.

Definition ready t u f :=
  exists a, reads env G t f a /\ reads env G u f a /\
    BottomCompare.bill a a<=f /\ BottomRawChain.via a f t u.

Lemma invert t u f : ready t u f -> ready u t f.
Proof.
  intros [a [l [r [eq rel]]]]. exists a. split;[exact r|].
  split;[exact l|]. split;[exact eq|]. now apply reverse.
Qed.

Lemma next t u f : item env t -> item env u -> ready t u f -> ready t u (S f).
Proof.
  intros mt mu [a [l [r [cost route]]]]. exists a.
  split;[exact (proj2 (improve mt l))|]. split;[exact (proj2 (improve mu r))|].
  split;[lia|]. now apply more.
Qed.

Lemma app_raw t u f a : item env t -> item env u ->
  reads env G t f a -> reads env G u f a -> BottomRawChain.via a f t u ->
  application t \/ application u -> defeq f env [] (ctx G) t u=Accept true.
Proof.
  intros mt mu l r route form.
  assert (ordinary : forall rec k, core_alpha_eq t u=false ->
      core_quick rec k (ctx G) t u=Accept None).
  { intros rec k miss. unfold core_quick. rewrite miss.
    destruct form as [(x & y & ->)|(x & y & ->)];[reflexivity|destruct t;reflexivity]. }
  assert (paid : CallEqualRaw.fee t u a a <=f).
  { apply BottomRawChain.open_via in route. unfold CallEqualRaw.fee.
    destruct route as [low|[[_ [alpha small]]|binders]].
    - change (BottomSelfRaw.fee a a<=f) in low.
      destruct (core_alpha_eq t u);[unfold BottomSelfRaw.fee in low;lia|exact low].
    - now rewrite alpha.
    - destruct form as [(x & y & ->)|(x & y & ->)].
      + destruct a;contradiction.
      + destruct a,t;contradiction. }
  rewrite (@CallEqualRaw.raw env _ f _ _ _ _
    (proj1 (improve mt l)) (proj1 (improve mu r)) ordinary).
  unfold CallEqualRaw.answer.
  now rewrite (proj2 (Nat.leb_le _ _) paid),(proj2 (BottomCompare.agrees a a) eq_refl),orb_true_r.
Qed.

Lemma app_ok t u f : item env t -> item env u -> ready t u f ->
  application t \/ application u -> check env G t u f=Accept tt.
Proof.
  intros mt mu [a [l [r [cost route]]]] form.
  unfold check,check_defeq. rewrite l,r. cbn [Syntax.bind].
  rewrite BottomCheck.conversion,(proj2 (Nat.leb_le _ _) cost),(proj2 (BottomCompare.agrees a a) eq_refl).
  cbn [Syntax.bind require]. now rewrite (@app_raw t u f a mt mu l r route form).
Qed.

Lemma always t u f : item env t -> item env u -> ready t u f ->
  check env G t u (S f)=Accept tt.
Proof.
  intros mt mu route. pose proof (next mt mu route) as bigger.
  destruct mt as [x|n s a b value x hit].
  - destruct mu as [y|m style c d v y hit'].
    + destruct route as [a [l [r [cost via]]]].
      apply (@BottomRawChecked.last env G x y (S f) a).
      * exact (proj2 (@BottomRawChecked.improve env G x f a l)).
      * exact (proj2 (@BottomRawChecked.improve env G y f a r)).
      * unfold BottomRawBound.self. lia.
      * exact (@BottomRawChain.leave a f x y via).
    + apply app_ok;[constructor|econstructor;exact hit'|assumption|right;eexists;eexists;reflexivity].
  - apply app_ok;[econstructor;exact hit|exact mu|assumption|left;eexists;eexists;reflexivity].
Qed.

(** Nonempty paths, with a common fuel budget on the edges.
    A direct successful edge need not have a successful converse
    by assumption. Both directions are derived below. *)
Inductive walk (f:nat) : expr -> expr -> Prop :=
| single t u : item env t -> item env u -> check env G t u f=Accept tt -> walk f t u
| join t w u : walk f t w -> walk f w u -> walk f t u.

Lemma endpoints f t u : walk f t u ->
  item env t /\ item env u /\ exists a, reads env G t f a.
Proof.
  induction 1 as [t u mt mu ok|t w u l [mt [_ read]] r [_ [mu _]]].
  - split;[exact mt|]. split;[exact mu|]. exact (@initial env G t u f mt ok).
  - auto.
Qed.

Lemma follow f t u a : walk f t u -> reads env G t f a ->
  reads env G u f a /\ BottomCompare.bill a a<=f /\ BottomRawChain.via a f t u.
Proof.
  induction 1 as [t u mt mu ok|t w u l first r second];intro read.
  - exact (@advance env G t u f a mt mu read ok).
  - destruct (first read) as [mid [le via]].
    destruct (second mid) as [finish [_ rest]]. split;[exact finish|].
    split;[exact le|]. exact (BottomRawChain.transitive via rest).
Qed.

Lemma ends f t u : walk f t u -> item env t /\ item env u /\ ready t u f.
Proof.
  intro route. destruct (endpoints route) as [mt [mu [a read]]].
  split;[exact mt|]. split;[exact mu|].
  exists a. split;[exact read|exact (follow route read)].
Qed.

Theorem direct f t u : walk f t u -> application t \/ application u ->
  check env G t u f=Accept tt /\ check env G u t f=Accept tt.
Proof.
  intros route form. destruct (ends route) as [mt [mu ready0]].
  split.
  - exact (app_ok mt mu ready0 form).
  - exact (app_ok mu mt (invert ready0) (proj1 (or_comm _ _) form)).
Qed.

Theorem named_endpoint f n t u : walk f (call n t) u ->
  check_defeq f env [] (ctx G) (call n t) u=Accept tt /\
  check_defeq f env [] (ctx G) u (call n t)=Accept tt.
Proof. intro run. apply (direct run). left. eexists;eexists;reflexivity. Qed.

Theorem path f t u : walk f t u ->
  check env G t u (S f)=Accept tt /\ check env G u t (S f)=Accept tt.
Proof.
  intro route. destruct (ends route) as [mt [mu ready0]].
  exact (conj (always mt mu ready0) (always mu mt (invert ready0))).
Qed.

End Ambient.

Print Assumptions reverse.
Print Assumptions more.
Print Assumptions app_raw.
Print Assumptions app_ok.
Print Assumptions always.
Print Assumptions follow.
Print Assumptions direct.
Print Assumptions named_endpoint.
Print Assumptions path.
