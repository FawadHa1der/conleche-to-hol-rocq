(** The output and arity are public. Only the input level is
    queried. The decision goal is one numerical rank or total collapse. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum OriginAxis OriginCollapse.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import ZeroFace ZeroFaceBlock.
From Joint Require Import ZeroFaceLive.
From Joint Require Import ZeroFaceTotal.
From Joint Require Import ZeroFaceExamples.
From Joint Require Import AxisPrefix.
From Joint Require Import AxisPrefixRow AxisPrefixOrigin AxisPrefixSpectrum
  AxisPrefixDetect AxisPrefixNormal HiddenModel HiddenCount HiddenBoard HiddenSolve UnaryBlind.
From Joint Require Import BlindRow BlindRowBlock.

Definition env k u v := world (fun _ => u) (fun _ => k) [(nameF,v)].
Definition ranking k v n (t:machine n) r :=
  forall u, vlevel_wf (S k) u -> (run t u = true <-> at_number (env k u v) r).
Definition collapse k v n (t:machine n) :=
  forall u, vlevel_wf (S k) u -> (run t u = true <-> collapsed (env k u v)).

Lemma valid_one k u v : vlevel_wf (S k) u -> vlevel_wf (S k) v ->
  valid (fun _ => u) (fun _ => k) [(nameF,v)].
Proof.
  intros a b. split.
  - cbn. repeat constructor;cbn;intuition discriminate.
  - intros i w [eq|[]]. injection eq as <- <-. exact (conj a b).
Qed.

Lemma regular_one k v : peaks (S k) v -> regular (fun _ => k) [(nameF,v)].
Proof. intros reg i w [eq|[]]. injection eq as <- <-. exact reg. Qed.

Fixpoint visit (xs:list nat) (ask:nat -> list nat) (f:nat -> nat -> bool) (g:bool -> bool) :
    machine (length xs) :=
  match xs as ys return machine (length ys) with
  | [] => stop (g false)
  | i::rest => query (ask i) (fun r => visit rest ask f (fun b => g (f i r || b)))
  end.

Lemma visit_run xs ask f u : forall g,
  run (visit xs ask f g) u = g (existsb (fun i => f i (val (ask i) u)) xs).
Proof. induction xs as [|i xs ih];intro g;[reflexivity|cbn [run visit existsb];apply ih]. Qed.

Definition digits k := seq 0 (S k).
Lemma budget k : length (digits k) = S k.
Proof. unfold digits. apply length_seq. Qed.

Definition rank_probe k v r :=
  let c := val [] v in
  query [] (fun a => visit (digits k)
    (fun i => ray i (ask_height false c a v i))
    (BlindRow.passes false c a v)
    (fun yes => (r =? 0) || ((a =? 0) && ((r <=? c) || yes)))).

Lemma no_start k u v : vlevel_wf (S k) u -> vlevel_wf (S k) v -> val [] u <> 0 ->
  forall r, at_number (env k u v) r -> r = 0.
Proof.
  intros wu wv pos r m. pose proof ((proj1 (rank_exact (valid_one wu wv) r)) m) as yr.
  destruct r as [|r];[reflexivity|].
  destruct (yr 0 ltac:(lia)) as (n & z & xs & _ & lo & _).
  pose proof (@mono _ u [] xs wu ltac:(intros [|i] _;apply Nat.le_0_l)).
  cbn beta in lo. lia.
Qed.

Lemma first k u v : vlevel_wf (S k) u -> vlevel_wf (S k) v -> peaks (S k) v ->
  val [] u = 0 -> forall r, at_number (env k u v) r <->
    r <= val [] v \/ scan false (S k) (val [] v) u v = true.
Proof.
  intros wu wv reg z r.
  pose proof (valid_one wu wv) as ok. pose proof (@regular_one k v reg) as good.
  assert (F : frontier (fun _ => u) [(nameF,v)] = val [] v).
  { unfold frontier. cbn [walk length find stepb fst snd]. unfold stepb. cbn [snd]. rewrite z.
    destruct (val [] v) eqn:e;[reflexivity|exact e]. }
  unfold env. rewrite (AxisPrefixSpectrum.rank ok good),<- (run_test ok good),F.
  unfold sweep. rewrite F. cbn [existsb fst snd]. rewrite z.
  cbn [Nat.leb Bool.eqb]. now rewrite orb_false_r.
Qed.

Theorem sufficient_rank k v r : vlevel_wf (S k) v -> peaks (S k) v ->
  ranking k v (rank_probe k v r) r.
Proof.
  intros wv reg u wu. unfold rank_probe. cbn [run]. rewrite visit_run.
  change (((r =? 0) || ((val [] u =? 0) && ((r <=? val [] v) ||
    scan false (S k) (val [] v) u v))) = true <-> at_number (env k u v) r).
  rewrite orb_true_iff,andb_true_iff,orb_true_iff,!Nat.eqb_eq,Nat.leb_le.
  destruct (Nat.eq_dec (val [] u) 0) as [z|nz].
  - rewrite (first wu wv reg z). intuition lia.
  - split;[|intro h;left;exact (no_start wu wv nz h)].
    intros [->|[bad _]];[|contradiction]. apply (proj2 (rank_exact (valid_one wu wv) 0)).
    intros;lia.
Qed.

Definition collapse_probe k v :=
  visit (digits k) (fun i => ray i 1) (BlindRow.passes true 0 0 v) (fun x => x).

Theorem sufficient_total k v : vlevel_wf (S k) v -> peaks (S k) v ->
  collapse k v (collapse_probe k v).
Proof.
  intros wv reg u wu. unfold collapse_probe. rewrite visit_run.
  pose proof (valid_one wu wv) as ok.
  destruct (Nat.eq_dec (val [] u) 0) as [z|nz].
  - pose proof (exits (S k) 0 u v) as e. unfold scan in e. rewrite z in e.
    unfold ask_height in e. unfold digits. rewrite e.
    split.
    + intro hit. apply (@trigger _ _ _ ok nameF v (or_introl eq_refl) hit).
      cbn beta. rewrite z. apply (proj2 (rank_exact ok 0)). intros;lia.
    + rewrite (AxisPrefixSpectrum.total ok (regular_one reg)). unfold possible.
      cbn [existsb fst snd]. rewrite orb_false_r. tauto.
  - split.
    + rewrite existsb_exists. intros [i [_ hit]].
      unfold BlindRow.passes in hit. rewrite andb_true_iff,Nat.leb_le in hit.
      pose proof (@mono _ u [] (ray i 1) wu ltac:(intros [|j] _;apply Nat.le_0_l)). lia.
    + intro all. exfalso.
      destruct (proj1 (AxisPrefixSpectrum.total ok (regular_one reg)) all) as [yes _].
      pose proof (proj2 (AxisPrefixSpectrum.rank ok (regular_one reg) 1) (or_intror yes)) as hit.
      exact (Nat.neq_succ_0 0 (no_start wu wv nz hit)).
Qed.

Print Assumptions valid_one.
Print Assumptions regular_one.
Print Assumptions visit_run.
Print Assumptions budget.
Print Assumptions no_start.
Print Assumptions first.
Print Assumptions sufficient_rank.
Print Assumptions sufficient_total.
