(** An exact two-parameter separation inside the well-typed fragment.
    The selected branch controls weak-head time. The discarded branch
    controls checked inference and comparison, via an annotation beyond
    the 256-node alpha shortcut. Raw comparison always costs three. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows ArrowReader ArrowControl TreeCheck TreeCheckCall
  TreeCheckProgram Discard DiscardInfer DiscardCheck.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint spine n := match n with
  | 0 => base
  | S k => arr base (spine k)
  end.

Lemma reflexive a : same_shape a a = true.
Proof. apply shape_exact; reflexivity. Qed.

Lemma length_spine n : nodes (spine n) = 3 + 4*n.
Proof.
  induction n; [reflexivity|].
  change (4 + nodes (spine n) = 3 + 4 * S n). lia.
Qed.

Lemma late l r : 256 < nodes (arr l r) ->
  cost (arr l r) (arr l r) = S (Nat.max (cost l l) (cost r r)).
Proof.
  intro u. cbn [cost]. rewrite fast, (proj2 (Nat.leb_gt _ _) u),andb_false_r.
  now rewrite reflexive.
Qed.

Lemma spine_cost n : cost (spine (n + 63)) (spine (n + 63)) = S n.
Proof.
  induction n.
  - assert (h : short (spine (0+63)) (spine (0+63)) = true).
    { apply fast_iff. split; [apply reflexive|rewrite length_spine;lia]. }
    exact (f_equal (fun b:bool => if b then 1 else
      S (Nat.max (cost base base) (cost (spine 62) (spine 62)))) h).
  - change (cost (arr base (spine (n+63))) (arr base (spine (n+63))) = S (S n)).
    rewrite late; [now rewrite IHn|].
    cbn [nodes base]. rewrite length_spine. lia.
Qed.

Definition heavy n := spine (n + 63).
Lemma heavy_cost n : cost (target (heavy n)) (target (heavy n)) = S (S n).
Proof.
  unfold heavy,target. rewrite late.
  - now rewrite spine_cost,Nat.max_id.
  - cbn [nodes base]. rewrite length_spine. lia.
Qed.

Fixpoint walk k := match k with
  | 0 => single base
  | S i => ap (single (target base)) (walk i)
  end.

Lemma walk_law k : tip (walk k) = base /\ steps (walk k) = k /\
  good (walk k) = true /\ budget (walk k) = 1.
Proof.
  induction k as [|k [t [s [g p]]]]; [repeat split|].
  cbn [walk tip steps good budget]. unfold price. rewrite t,s,g,p. repeat split.
Qed.

Definition grid k n := branch true (target base) (target (heavy n))
  (walk k) (single (heavy n)).
Lemma grid_law k n : tip (grid k n) = base /\ steps (grid k n) = S k /\
  good (grid k n) = true /\ budget (grid k n) = S (S n).
Proof.
  destruct (walk_law k) as [t [s [g p]]].
  cbn [grid tip steps good budget pick]. unfold price,fits,match_type.
  cbn [tip]. rewrite t,s,g,p,heavy_cost,!reflexive. repeat split.
Qed.

Lemma pair_law k n : agrees (grid k n) (single base) = true /\
  raw_cost (grid k n) (single base) = 3 /\ check_cost (grid k n) (single base) = 3 + n.
Proof.
  destruct (grid_law k n) as [t [_ [g p]]].
  assert (e : equal_type (grid k n) (single base) = true).
  { unfold equal_type, answer. now rewrite t. }
  assert (d : direct (grid k n) (single base) = false) by reflexivity.
  assert (r : raw_cost (grid k n) (single base) = 3).
  { unfold raw_cost. rewrite d.
    change (proof_cost (answer (grid k n)) (answer (single base)) = 3).
    unfold answer. now rewrite t. }
  split; [unfold agrees; now rewrite g,e|]. split; [exact r|].
  unfold check_cost,followed,type_cost,answer.
  rewrite (demand_good g),p,g,r,e,t.
  change (Nat.max (3+n) 3 = 3+n). lia.
Qed.

Theorem independent env ps g k n fuel :
  let z := out (grid k n) in
  whnf fuel env ps g z = timed (2+k) fuel (iden base) /\
  defeq fuel env ps g z (iden base) = timed 3 fuel true /\
  infer fuel env ps g z = timed (3+n) fuel (T (target base)) /\
  check_defeq fuel env ps g z (iden base) = timed (3+n) fuel tt.
Proof.
  intro z. unfold z.
  destruct (grid_law k n) as [t [s [u p]]].
  destruct (pair_law k n) as [a [r c]].
  split; [rewrite reduction,t,s;reflexivity|].
  split.
  - change (defeq fuel env ps g (out (grid k n)) (out (single base)) = timed 3 fuel true).
    rewrite raw by (first [assumption|reflexivity]). rewrite r.
    apply andb_true_iff in a as [_ a]. apply andb_true_iff in a as [_ e].
    now rewrite e,orb_true_r.
  - split.
    + rewrite inference,(demand_good u),t,p,u. reflexivity.
    + change (check_defeq fuel env ps g (out (grid k n)) (out (single base)) = timed (3+n) fuel tt).
      rewrite checked,a,c. reflexivity.
Qed.

Theorem well_typed {E} (wf : VEnvWF E) U G k n :
  VIsDefEq E U G (view (grid k n)) (fn base) (A (target base)).
Proof.
  destruct (grid_law k n) as [t [_ [u _]]].
  pose proof (@same_result E U G wf _ u) as h. now rewrite t in h.
Qed.

Print Assumptions spine.
Print Assumptions reflexive.
Print Assumptions length_spine.
Print Assumptions late.
Print Assumptions spine_cost.
Print Assumptions heavy.
Print Assumptions heavy_cost.
Print Assumptions walk.
Print Assumptions walk_law.
Print Assumptions grid.
Print Assumptions grid_law.
Print Assumptions pair_law.
Print Assumptions independent.
Print Assumptions well_typed.
