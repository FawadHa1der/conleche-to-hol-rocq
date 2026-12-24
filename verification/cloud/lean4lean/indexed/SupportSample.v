(** Read one complete row using only oracle access to its output.
    The entry probe determines the second question. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SupportCost SupportBoard SupportProfile.

Record sample := snapshot {
  start : nat;
  floor : nat;
  high : nat
}.

Definition top q := Nat.max (start q) (floor q).
Definition crosses_at q b :=
  (start q <=? b) && ((b <? floor q) || (top q <? high q)).
Definition escapes_at q := top q + floor q <? high q.

Definition read U s u v :=
  let c := val s u in
  let h := val s v in
  snapshot c h (val (board U s u (Nat.max c h) h) v).

Theorem read_cut U s u v b : face U s s -> vlevel_wf U u -> vlevel_wf U v ->
  (crosses_at (read U s u v) b = true <-> exists xs, face U s xs /\ leap u v b xs).
Proof.
  intros p wu wv. rewrite (cuts b p wu wv).
  unfold crosses_at,top,read. cbn [start floor high].
  rewrite andb_true_iff,orb_true_iff,Nat.leb_le,!Nat.ltb_lt.
  pose proof (@observe U s u v (Nat.max (val s u) (val s v)) 0 (val s v)
    p wu wv ltac:(lia) ltac:(lia) ltac:(lia)) as eq.
  rewrite Nat.add_0_r in eq. now rewrite eq.
Qed.

Theorem read_escape U s u v : face U s s -> vlevel_wf U u -> vlevel_wf U v ->
  (escapes_at (read U s u v) = true <-> exists xs, face U s xs /\ gap u v xs).
Proof.
  intros p wu wv. rewrite (escape p wu wv).
  unfold escapes_at,top,read. cbn [start floor high].
  rewrite Nat.ltb_lt. apply observe;auto;lia.
Qed.

Lemma binary U s : In s (grid U 1) -> face U s s.
Proof.
  revert s. induction U as [|U ih];intros s m [|i] lt;try lia;
    cbn [grid] in m;apply in_flat_map in m as [x [inside m]];
    apply in_map_iff in m as [ys [<- m]];cbn [nth].
  - apply in_seq in inside. lia.
  - apply ih;auto;lia.
Qed.

Lemma covered U xs : exists s, In s (grid U 1) /\ face U s xs.
Proof.
  assert (cap : Forall (fun x => x <= 1) (map (Nat.min 1) xs)).
  { apply Forall_forall. intros x m. apply in_map_iff in m as [a [<- _]]. lia. }
  destruct (on_grid U cap) as [s [m eq]]. exists s. split;[exact m|].
  intros i inside. rewrite (eq i inside),map_zero by reflexivity. reflexivity.
Qed.

Lemma count U : length (grid U 1) = 2^U.
Proof.
  induction U as [|U ih];[reflexivity|].
  change (length (map (cons 0) (grid U 1) ++ map (cons 1) (grid U 1) ++ []) = 2^S U).
  rewrite !length_app,!length_map,ih. cbn [Nat.pow length]. lia.
Qed.

Definition row U u v := map (fun s => read U s u v) (grid U 1).
Definition hit qs b := existsb (fun q => crosses_at q b) qs.
Definition exitb := existsb escapes_at.

Lemma row_cut U u v b : vlevel_wf U u -> vlevel_wf U v ->
  (hit (row U u v) b = true <-> exists xs, leap u v b xs).
Proof.
  intros wu wv. unfold hit,row. rewrite existsb_exists. split.
  - intros [q [m cut]]. apply in_map_iff in m as [s [<- m]].
    apply (read_cut b (binary m) wu wv) in cut as [xs [_ h]]. now exists xs.
  - intros [xs h]. destruct (covered U xs) as [s [m f]].
    exists (read U s u v). split;[apply in_map_iff;now exists s|].
    apply (read_cut b (binary m) wu wv). now exists xs.
Qed.

Lemma row_escape U u v : vlevel_wf U u -> vlevel_wf U v ->
  (exitb (row U u v) = true <-> exists xs, gap u v xs).
Proof.
  intros wu wv. unfold exitb,row. rewrite existsb_exists. split.
  - intros [q [m cut]]. apply in_map_iff in m as [s [<- m]].
    apply (read_escape (binary m) wu wv) in cut as [xs [_ h]]. now exists xs.
  - intros [xs h]. destruct (covered U xs) as [s [m f]].
    exists (read U s u v). split;[apply in_map_iff;now exists s|].
    apply (read_escape (binary m) wu wv). now exists xs.
Qed.

Print Assumptions read_cut.
Print Assumptions read_escape.
Print Assumptions binary.
Print Assumptions covered.
Print Assumptions count.
Print Assumptions row_cut.
Print Assumptions row_escape.
