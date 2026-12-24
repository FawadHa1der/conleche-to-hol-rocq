(** The fast strategy must use height D+1 even when the actual
    output origin is small. A second output query removes this cost. *)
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
From Joint Require Import BlindRow BlindRowBlock BlindRowMachine HiddenLower HiddenWitness
  BlindRowHard BlindRowExact.
From Joint Require Import BothTotal BothTotalLower BothTotalExact BothTotalCap.

Lemma constant_miss k D n (t:strategy n) u :
  restricted k D t -> vlevel_wf (S k) u -> forall c, c <= D ->
    result t u (strat_numeral c) <> true.
Proof.
  intros ok wu c le. destruct (constant k c) as [w p].
  rewrite (ok _ _ wu w p ltac:(rewrite strat_numeral_eval;assumption)).
  exact (@no_constant k u c wu).
Qed.

Theorem necessary k D n (t:strategy n) : restricted k D t -> S k+1 <= n.
Proof.
  intro ok. destruct (forced ok) as (u & wu & yes & many).
  destruct (Nat.lt_ge_cases n (S k+1));[|assumption].
  exfalso. apply (@constant_miss k D n t u ok wu D (le_n _)).
  rewrite <- (@input_only n t u (hiding (S k) D) ltac:(lia)). exact yes.
Qed.

Theorem adaptive_height k D n (t:strategy n) H :
  restricted k D t -> capped k D t H -> forall c, c <= D -> S c <= H c.
Proof.
  intros good cap c le. destruct (Nat.le_gt_cases (S c) (H c));[assumption|].
  destruct (tall_spec k c) as (w & p & z & yes).
  destruct (constant k c) as [wf reg].
  pose proof (cap VLZero _ I wf reg ltac:(rewrite strat_numeral_eval;assumption)) as low.
  rewrite strat_numeral_eval in low.
  pose proof (@bounded n t c (H c) ltac:(lia) low) as eq.
  exfalso. apply (@constant_miss k D n t VLZero good I c le).
  rewrite eq. exact (proj2 (good VLZero _ I w p ltac:(lia)) yes).
Qed.

(** Before the first output query, behavior is independent of the
    output. An actual transcript on a small constant therefore caps
    that query even on the two large-origin instances. *)
Lemma hidden n (t:strategy n) U D u c h :
  h <= D -> within t u (strat_numeral c) h ->
  n <= S (spent t u (hiding U D)) ->
  result t u (hiding U D) = result t u (strat_numeral D).
Proof.
  intro cap. induction t as [b|n xs f ih|n xs f ih];[reflexivity| |].
  - intros [_ go] le. cbn [spent] in le. apply ih;[exact go|lia].
  - intros [small go] le. cbn [result]. cbn [spent] in le.
    assert (eq : val xs (hiding U D) = val xs (strat_numeral D)).
    { unfold hiding. cbn [vlevel_eval]. rewrite strat_numeral_eval. apply Nat.max_l.
      apply collect_bound. intros i _. specialize (small i). lia. }
    rewrite <- eq. apply input_only. lia.
Qed.

Theorem fixed_height k D n (t:strategy n) H :
  restricted k D t -> capped k D t H -> n < S k + 2 ->
  forall c, c <= D -> S D <= H c.
Proof.
  intros ok cap few c le.
  destruct (forced ok) as (u & wu & yes & many).
  destruct (Nat.le_gt_cases (S D) (H c));[assumption|].
  destruct (constant k c) as [wf reg].
  pose proof (cap u _ wu wf reg ltac:(rewrite strat_numeral_eval;assumption)) as low.
  rewrite strat_numeral_eval in low.
  pose proof (@hidden n t (S k) D u c (H c) ltac:(lia) low ltac:(lia)) as eq.
  exfalso. apply (@constant_miss k D n t u ok wu D (le_n _)).
  rewrite <- eq. exact yes.
Qed.

Theorem spectrum k D n H :
  ((exists t:strategy n, restricted k D t /\ capped k D t H) <->
    (S k+1 <= n /\ forall c, c <= D -> S D <= H c) \/
    (S k+2 <= n /\ forall c, c <= D -> S c <= H c)).
Proof.
  split.
  - intros [t [ok cap]]. destruct (Nat.lt_ge_cases n (S k + 2)) as [few|many].
    + left. exact (conj (necessary ok) (fixed_height ok cap few)).
    + right. exact (conj many (adaptive_height ok cap)).
  - intros [[le ge]|[le ge]].
    + induction le as [|n le ih].
      * exists (short (S k) D). exact (conj (@fast k D) (@small_enough k D H ge)).
      * destruct ih as [t [good cap]]. exists (ask_input [] (fun _ => t)).
        split;intros u v wu wv p small;[apply good;assumption|].
        split;[intros [|i];cbn;lia|exact (cap u v wu wv p small)].
    + induction le as [|n le ih].
      * exists (BothTotal.gather (S k) conclude). split.
        -- intros u v wu wv p _. exact (@BothTotal.upper k u v wu wv p).
        -- intros u v wu wv p small.
           set (h := fun c => if c <=? D then H c else S c).
           assert (safe : forall c, S c <= h c).
           { intro c. unfold h. destruct (Nat.leb_spec c D);[apply ge;assumption|lia]. }
           pose proof (@BothTotal.height k h safe u v wu wv p) as holds.
           unfold h in holds. now rewrite (proj2 (Nat.leb_le _ _) small) in holds.
      * destruct ih as [t [good cap]]. exists (ask_input [] (fun _ => t)).
        split;intros u v wu wv p small;[apply good;assumption|].
        split;[intros [|i];cbn;lia|exact (cap u v wu wv p small)].
Qed.

Print Assumptions constant_miss.
Print Assumptions necessary.
Print Assumptions adaptive_height.
Print Assumptions hidden.
Print Assumptions fixed_height.
Print Assumptions spectrum.
