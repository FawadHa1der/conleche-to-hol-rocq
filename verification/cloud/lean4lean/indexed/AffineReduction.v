(** One imax per Boolean variable suffices in the input. With the
    exclusive pairs, satisfiability is concentrated at cut one.
    Every other positive cut and escape test only for empty clauses. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Numerical Unbounded Escape LabelledProgram
  LimitDecl MultiDecl FlexDecl SharedDecl SharedLevel SharedSearch SharedSpectrum
  SharedContext SharedProgram SharedCNF SharedSAT AffineGuard AffineBox AffineSharp.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition rank d : ranks := fun _ => wall d.
Definition model d f := world (rank d) (K d) (rows f).

Lemma configured d f : scoped d f -> valid (rank d) (K d) (rows f).
Proof.
  intro sc. split; [exact (proj1 (installed sc))|].
  intros n v m. exact (conj (wall_wf d) (proj2 (proj2 (installed sc) n v m))).
Qed.

Lemma free d f : crosses (rank d) (rows f) 0.
Proof.
  assert (zero : vlevel_eval [] (wall d) = 0).
  { induction d; [reflexivity|]. cbn [wall vlevel_eval]. rewrite IHd. reflexivity. }
  exists nameF,(output f),[]. split; [now left|].
  unfold leap,rank,output. cbn [vlevel_eval]. lia.
Qed.

(** At cut one the signal penalty of the earlier reduction is dormant. *)
Lemma dormant d xs :
  vlevel_eval xs (wall d) <= 1 -> vlevel_eval xs (input d) <= 1.
Proof.
  induction d as [|d ih]; [auto|].
  cbn [input wall penalty exclusive vlevel_eval]. intro h.
  specialize (ih ltac:(lia)). unfold vlevel_imax_nat in *.
  destruct (vlevel_eval xs (pos d)), (vlevel_eval xs (neg d)); lia.
Qed.

Theorem middle d f : scoped d f -> (crosses (rank d) (rows f) 1 <-> satisfiable f).
Proof.
  intro sc. split.
  - intros [n [v [xs [[e|[]] [lo hi]]]]]. injection e as <- <-.
    apply (witness_high sc). exists nameF,(output f),xs.
    split; [now left|]. exact (conj (dormant lo) hi).
  - intros [p sat]. exists nameF,(output f),(encode d p 2). split; [now left|].
    split.
    + change (vlevel_eval (encode d p 2) (wall d) <= 1).
      assert (bound : forall k, k <= d -> vlevel_eval (encode d p 2) (wall k) <= 1).
      { induction k as [|k ih]; intro le; [cbn;lia|].
        specialize (ih ltac:(lia)). destruct (@get d p 2 k le) as [a b].
        cbn [wall exclusive vlevel_eval]. rewrite a,b.
        destruct (p k);cbn [negb bit vlevel_imax_nat];lia. }
      apply bound,le_n.
    + pose proof (signal 2 sc sat). unfold output. cbn [vlevel_eval]. lia.
Qed.

(** Above cut one both slots may be on. An empty clause still blocks
    the signal, and every other source is bounded by the wall. *)
Definition both d t := t :: repeat 1 (d+d).

Lemma lit d t i : i < d ->
  vlevel_eval (both d t) (pos i) = 1 /\ vlevel_eval (both d t) (neg i) = 1.
Proof.
  intro h. unfold both,pos,neg. cbn [vlevel_eval nth]. split; apply nth_repeat_lt;lia.
Qed.

Lemma two d t k : k <= d -> vlevel_eval (both d t) (wall k) <= 2.
Proof.
  induction k as [|k ih]; intro le; [cbn;lia|].
  specialize (ih ltac:(lia)). destruct (@lit d t k le) as [a b].
  cbn [wall exclusive vlevel_eval]. rewrite a,b. cbn [vlevel_imax_nat];lia.
Qed.

Lemma transmit d t f : scoped d f -> ~ In [] f ->
  t <= vlevel_eval (both d t) (output f).
Proof.
  intros sc nz. unfold output. cbn [vlevel_eval].
  eapply Nat.le_trans; [|apply Nat.le_max_r].
  induction f as [|c cs ih]; [exact (le_n t)|].
  specialize (ih (fun k m => sc k (or_intror m)) (fun m => nz (or_intror m))).
  destruct c as [|[i b] c]; [exfalso; apply nz;now left|].
  destruct (@lit d t i (sc _ (or_introl eq_refl) _ (or_introl eq_refl))) as [l r].
  cbn [gates disj vlevel_eval]. unfold vlevel_imax_nat.
  destruct b;cbn [wire fst snd]; [rewrite l|rewrite r];
    destruct (Nat.max 1 (vlevel_eval (both d t) (disj c))) eqn:e; lia.
Qed.

Lemma slot_le d i xs : i < d ->
  vlevel_eval xs (pos i) <= vlevel_eval xs (wall d) /\
  vlevel_eval xs (neg i) <= vlevel_eval xs (wall d).
Proof.
  induction d as [|d ih]; intro h; [lia|]. cbn [wall exclusive vlevel_eval].
  destruct (Nat.eq_dec i d); [subst|specialize (ih ltac:(lia));lia].
  unfold vlevel_imax_nat. destruct (vlevel_eval xs (neg d));lia.
Qed.

Lemma blocked d f xs : scoped d f -> In [] f ->
  vlevel_eval xs (output f) <= Nat.max 1 (vlevel_eval xs (wall d)).
Proof.
  intros sc m. unfold output. cbn [vlevel_eval].
  apply Nat.max_le_compat; [apply le_n|].
  induction f as [|c cs ih]; [contradiction|].
  cbn [gates vlevel_eval]. destruct m as [e|m]; [subst c; cbn;lia|].
  specialize (ih (fun k a => sc k (or_intror a)) m).
  assert (bound : vlevel_eval xs (disj c) <= vlevel_eval xs (wall d)).
  { specialize (sc c (or_introl eq_refl)). induction c as [|[i b] c step]; [cbn;lia|].
    specialize (step (fun l a => sc l (or_intror a))).
    pose proof (@slot_le d i xs (sc _ (or_introl eq_refl))).
    destruct b;cbn [wire fst snd disj vlevel_eval];lia. }
  unfold vlevel_imax_nat. destruct (vlevel_eval xs (disj c));lia.
Qed.

Theorem later d f b : scoped d f -> 2 <= b ->
  (crosses (rank d) (rows f) b <-> ~ In [] f).
Proof.
  intros sc le. split.
  - intros [n [v [xs [[e|[]] [lo hi]]]]] m. injection e as <- <-.
    pose proof (blocked xs sc m). unfold rank in lo;lia.
  - intro h. exists nameF,(output f),(both d (S b)). split; [now left|].
    split; [exact (Nat.le_trans _ _ _ (two (S b) (le_n d)) le)|exact (transmit (S b) sc h)].
Qed.

Theorem escape d f : scoped d f -> (escapes (rank d) (rows f) <-> ~ In [] f).
Proof.
  intro sc. split.
  - intros [n [v [xs [[e|[]] hi]]]] m. injection e as <- <-.
    pose proof (blocked xs sc m). unfold gap,rank in hi. rewrite output_depth in hi. lia.
  - intro h. exists nameF,(output f),(both d 4). split; [now left|].
    pose proof (transmit 4 sc h). pose proof (two 4 (le_n d)).
    unfold gap,rank. rewrite output_depth. lia.
Qed.

(** With the original signal penalty escape itself encodes SAT. *)
Theorem original_escape d f : scoped d f -> (escapes (J d) (rows f) <-> satisfiable f).
Proof.
  intro sc. split; [|exact (free_signal sc)].
  intros [n [v [xs [[e|[]] hi]]]]. injection e as <- <-.
  unfold gap,J in hi. rewrite output_depth in hi. unfold output in hi. cbn [vlevel_eval] in hi.
  exists (decode xs). apply (extract sc). lia.
Qed.

Section Semantics.
Context {d:nat} {f:formula} (sc:scoped d f).
Let ok := configured sc.

Theorem trace_and_start :
  VEnvDeclsWF [VDInduct (block (rank d) (K d) (rows f))] (model d f) /\
  at_number (model d f) 1 /\ labelled_programs (model d f) /\
  ~ DefEqInjectivity (model d f).
Proof.
  exact (conj (trace ok) (conj (proj2 (start_exact ok) (free d f))
    (conj (proj2 (proj1 (program_exact ok)) (free d f))
      (proj1 (preservation ok (free d f)))))).
Qed.

Theorem second : at_number (model d f) 2 <-> satisfiable f.
Proof.
  unfold model. rewrite (rank_exact ok), <- (middle sc). split.
  - intro h. exact (h 1 (le_n _)).
  - intros h [|b] le; [exact (free _ _)|]. replace b with 0 by lia. exact h.
Qed.

Lemma all_iff : (forall b, crosses (rank d) (rows f) b) <-> satisfiable f.
Proof.
  split; [intro h;apply (middle sc),h|].
  intros h [|[|b]]; [apply free|now apply (middle sc)|].
  apply (later sc); [lia|]. intros m. destruct h as [p h]. destruct (h _ m) as [l [[] _]].
Qed.

Theorem numbers : numerical (model d f) <-> satisfiable f.
Proof. unfold model. rewrite (numerical_iff ok), (all_spec ok). exact all_iff. Qed.

Theorem full : collapsed (model d f) <-> satisfiable f.
Proof.
  unfold model. rewrite (total ok), all_iff. split; [tauto|].
  intro h. split; [exact h|]. apply (escape sc). intro m.
  destruct h as [p h]. destruct (h _ m) as [l [[] _]].
Qed.

Theorem preservation_iff : HeadPreserves (model d f) <-> satisfiable f.
Proof.
  rewrite <- full. unfold model.
  exact (iff_trans (proj1 (proj2 (preservation ok (free d f)))) (iff_sym (collapse_exact ok))).
Qed.
End Semantics.

Lemma wall_cost d : nodes (wall d) = 1 + 7*d /\ depth (wall d) <= 1.
Proof.
  induction d as [|d [ih dp]]; [cbn;lia|].
  cbn [nodes depth wall exclusive pos neg];lia.
Qed.

Theorem cost d f :
  nodes (wall d) + nodes (output f) = 5 + 7*d + 2 * (length f + length (concat f)) /\
  forall cap b, length (candidates (arity d) cap (wall d) b) = 2 ^ d.
Proof.
  split.
  - unfold output. cbn [nodes]. rewrite gates_cost,(proj1 (wall_cost d)). lia.
  - intros. now rewrite candidate_count,guard_count.
Qed.

Print Assumptions configured.
Print Assumptions free.
Print Assumptions dormant.
Print Assumptions middle.
Print Assumptions lit.
Print Assumptions two.
Print Assumptions transmit.
Print Assumptions slot_le.
Print Assumptions blocked.
Print Assumptions later.
Print Assumptions escape.
Print Assumptions original_escape.
Print Assumptions trace_and_start.
Print Assumptions second.
Print Assumptions all_iff.
Print Assumptions numbers.
Print Assumptions full.
Print Assumptions preservation_iff.
Print Assumptions wall_cost.
Print Assumptions cost.
