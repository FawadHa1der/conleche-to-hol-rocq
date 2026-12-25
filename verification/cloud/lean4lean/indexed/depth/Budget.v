(** Metadata nested inside an identity definition consumes depth
    locally. The rest of the current round retains the original
    callbacks and later rounds recover the original depth. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker WhnfPolicy EagerPolicy.
From Front Require Import HeadScan HeadStep.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint tags h x := match h with 0=>x | S k=>EMData (tags k x) end.
Definition fn j b a h := ELam j b a (tags h (EBVar 0)).
Definition named env n := exists i ty hint v,find_decl n env=Some (row i ty hint v).
Definition relay env n h := exists i ty hint j b a,
  find_decl n env=Some (row i ty hint (Some (fn j b a h))).

Lemma subst j b a h x : core_beta (fn j b a h) [x]=tags h x.
Proof.
  assert (eq:instantiate_many (tags h (EBVar 0)) [x]=tags h x).
  { induction h;[reflexivity|exact (f_equal EMData IHh)]. }
  destruct h;exact eq.
Qed.
Lemma present env n h : relay env n h -> named env n.
Proof. intros (i & ty & hint & j & b & a & hit). now exists i,ty,hint,(Some (fn j b a h)). Qed.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).
Local Abbreviation local f := (whnf_core_method (checker_mode mode f env ps) false g).

Lemma pay f h x : local f (tags h x)=local (f-h) x.
Proof.
  induction h as [|h ih] in f|-*;[now rewrite Nat.sub_0_r|].
  destruct f as [|f];[reflexivity|exact (ih f)].
Qed.

Lemma inside f j b a h x :
  whnf_core_step (checker_mode mode f env ps) f env ps false g
    (EApp (fn j b a h) x)=local (f-h) x.
Proof.
  destruct f as [|f];[reflexivity|].
  change (local (S f) (core_beta (fn j b a h) [x])=local (S f-h) x).
  rewrite subst. apply pay.
Qed.

Lemma paid f n t : named env n ->
  local f (call n t)=if 2<=?f then Accept (call n t) else Decline OutOfFuel.
Proof.
  intros (i & ty & hint & v & hit).
  destruct f as [|[|f]];[reflexivity|reflexivity|].
  exact (@HeadStep.rebuilt mode env ps g n i ty hint v hit f t).
Qed.

Lemma same_round f j b a h n t : named env n ->
  step mode env ps g f (EApp (fn j b a h) (call n t))=
    if h+2<=?f then step mode env ps g f (call n t) else Decline OutOfFuel.
Proof.
  intro found. unfold step,whnf_round_step. rewrite inside,(@paid _ _ _ found).
  change (whnf_core_step (checker_mode mode f env ps) f env ps false g (call n t))
    with (local (S f) (call n t)). rewrite (@paid _ _ _ found).
  destruct (Nat.leb_spec (h+2) f).
  - rewrite (proj2 (Nat.leb_le 2 (f-h))) by lia.
    rewrite (proj2 (Nat.leb_le 2 (S f))) by lia. reflexivity.
  - rewrite (proj2 (Nat.leb_gt 2 (f-h))) by lia. reflexivity.
Qed.

Theorem restore m f j b a h n t : named env n ->
  run m f (EApp (fn j b a h) (call n t))=
    if h+2<=?f then run m f (call n t) else Decline OutOfFuel.
Proof.
  intros found. destruct m as [|m];[destruct (_<=?_);reflexivity|].
  cbn [run_whnf_rounds]. rewrite same_round by assumption. now destruct (_<=?_).
Qed.

Theorem skip m f k h n t : relay env k h -> named env n ->
  run m f (call k (call n t))=
    if h+2<=?f then run (m-1) f (call n t) else Decline OutOfFuel.
Proof.
  intros (i & ty & hint & j & b & a & hit) found.
  destruct m as [|m];[destruct (_<=?_);reflexivity|].
  change (call k (call n t)) with (start false (call k (call n t))).
  cbn [run_whnf_rounds].
  rewrite (@HeadStep.first mode env ps g k i ty hint _ hit f false (call n t)
    ltac:(intro v;reflexivity)).
  destruct f as [|f].
  - destruct (Nat.leb_spec (h+2) 0);[lia|reflexivity].
  - replace (enter false (S f)) with true by reflexivity. cbn [Syntax.bind]. rewrite restore by assumption.
    now replace (S m-1) with m by lia.
Qed.
End Run.

Print Assumptions subst.
Print Assumptions present.
Print Assumptions pay.
Print Assumptions inside.
Print Assumptions paid.
Print Assumptions same_round.
Print Assumptions restore.
Print Assumptions skip.
