(** The three table arrays and EREC are fixed on every prefix of a
    worker call, including a prefix entering a callee or the next loop. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLProtectedArray AguaLPendingPool
  AguaLPendingLqPath AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLProtectedArray AguaLPendingPool AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMissTables.
Local Notation P := AguaCheckerSourceProgram.

Definition tables : list nat := [129%nat;130%nat;131%nat].
Definition watched := 136%nat :: tables.
Lemma checked : forallb (fun n => arrayProgramSafeb n allowed P) watched = true.
Proof. vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U exec invoke.
Definition Frame m t := forall a, In (arr a) watched -> words t a = words m a.
Definition Row m p := exists a i v, In (arr a) tables /\
  ld64 m a i = Ok v /\ v <> W 0 /\ p = sub v (W 1).

Lemma transfer m t p : Frame m t -> Row t p -> Row m p.
Proof.
  intros Keep (a & i & v & Tab & Read & Other & Eq).
  exists a,i,v. unfold ld64 in Read. rewrite (Keep a (or_intror Tab)) in Read.
  exact (conj Tab (conj Read (conj Other Eq))).
Qed.
Lemma closed n : In n watched -> ArrayClosed n allowed P.
Proof.
  intro I. apply array_program_closed. pose proof checked as All.
  rewrite forallb_forall in All. exact (All n I).
Qed.

Lemma prefix root fuel args initial owner n c s :
  allowed root = true ->
  Reach root fuel args initial owner n c s ->
  forall a, In (arr a) watched ->
    arraySafeb (arr a) allowed c = true /\ words (heap s) a = words initial a.
Proof.
  intros Allowed Path a Known. pose proof (closed _ Known) as Check.
  induction Path as
    [fd Lookup|owner k u v s Path IH|owner k u v s mid Path IH Run
    |owner k test u v s b Path IH Cond|owner k test u s Path IH Cond
    |owner k test u s mid Path IH Cond Run
    |owner k outputs f es s vs fd Path IH Args Lookup].
  - exact (conj (Check _ _ Allowed Lookup) eq_refl).
  - destruct IH as [Safe Keep]. apply andb_true_iff in Safe as [Left Right]. exact (conj Left Keep).
  - destruct IH as [Safe Keep]. apply andb_true_iff in Safe as [Left Right].
    split; [exact Right|]. rewrite <- Keep.
    exact (step_array_preserved _ _ _ _ Check (exec_array_preserved _ _ _ k Check)
      _ _ _ _ Left Run a eq_refl).
  - destruct IH as [Safe Keep]. apply andb_true_iff in Safe as [Left Right].
    split; [destruct b;assumption|exact Keep].
  - exact IH.
  - destruct IH as [Safe Keep]. split; [exact Safe|]. rewrite <- Keep.
    exact (step_array_preserved _ _ _ _ Check (exec_array_preserved _ _ _ k Check)
      u s Normal mid Safe Run a eq_refl).
  - destruct IH as [Safe Keep]. exact (conj (Check _ _ Safe Lookup) Keep).
Qed.
Theorem preserved root fuel args initial owner n c s :
  allowed root = true ->
  Reach root fuel args initial owner n c s -> Frame initial (heap s).
Proof. intros Good Path a Known. exact (proj2 (prefix _ _ _ _ _ _ _ _ Good Path a Known)). Qed.
End AguaLPendingMissTables.
