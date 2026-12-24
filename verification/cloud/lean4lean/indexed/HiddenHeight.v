(** Query count and coordinate bounds are separate obstructions.
    At Boolean heights a masked coordinate never matters. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel OriginAxis ZeroFaceLive AxisPrefix
  AxisPrefixDetect AxisPrefixNormal HiddenModel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

From Joint Require Import HiddenWitness HiddenUpper.

Fixpoint boolean n (t:machine n) :=
  match t with
  | stop _ => True
  | query xs next => Forall (fun a => a <= 1) xs /\ forall r, boolean (next r)
  end.

Lemma collision n (t:machine n) U :
  boolean t -> run t (mask U 0) = run t (omit U 0).
Proof.
  induction t as [b|n xs next ih];[reflexivity|].
  intros [small cont]. cbn [run].
  assert (agree : val xs (mask U 0) = val xs (omit U 0)).
  { unfold mask. cbn [vlevel_eval]. unfold vlevel_imax_nat.
    assert (le : nth 0 xs 0 <= 1) by (destruct xs;inversion small;cbn;lia).
    destruct (val xs (omit U 0));lia. }
  rewrite agree. apply ih,cont.
Qed.

Theorem impossible U n (t:machine n) : 2 <= U -> boolean t -> ~solves U t.
Proof.
  intros two low ok.
  destruct (@omit_spec U 0 two ltac:(lia)) as (fo & do' & yes).
  destruct (@mask_spec U 0 two ltac:(lia)) as (fm & dm & no).
  pose proof (collision U low) as eq.
  rewrite (ok _ fo do'),(ok _ fm dm),yes,no in eq. discriminate.
Qed.

Theorem trivial U : U <= 1 -> solves U (stop true).
Proof.
  intros small v wf dep. cbn [run].
  assert (z : val [] v = 0) by (pose proof (at_origin v);lia).
  unfold recognize. rewrite z,(HiddenUpper.low wf dep). cbn [andb]. symmetry. apply Nat.leb_le.
  destruct U as [|[|n]];[exact (Nat.le_trans _ _ _ (at_origin v) ltac:(lia))| |lia].
  change (val (ray 0 (allowance v 1 0)) v <= 1).
  unfold allowance. destruct (live v 0) eqn:e.
  - eapply Nat.le_trans;[apply (@cap v _ 1)|lia].
    intros [|[|i]];cbn [ray nth repeat app];lia.
  - rewrite (@stationary v 0 e 2),z. lia.
Qed.

Print Assumptions collision.
Print Assumptions impossible.
Print Assumptions trivial.
