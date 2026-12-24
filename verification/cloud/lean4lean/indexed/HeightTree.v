(** A six-query upper bound with coordinates at most two. The
    singleton splits use rank two in place of rank one, so only
    the zero/nonzero distinction matters at those nodes. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel LevelPeak LevelAxis AdaptiveSupport
  AdaptiveTests AdaptiveOrder AdaptiveThree AdaptiveThreeTree AdaptiveLower AdaptiveExact.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import HeightLower.

Definition first :=
  choose 7
    (choose 5 stop (choose 9 stop (last 2) stop) (choose 2 stop (last 10) stop))
    (split 0 (choose 9 stop (last 3) stop) (choose 5 stop (last 9) stop))
    (split 0 (choose 3 stop (last 11) stop) (last 5)).
Definition second :=
  choose 2
    (choose 8 stop (choose 10 stop (last 6) stop) (choose 6 stop (last 11) stop))
    (choose 8 stop (last 10) stop)
    (split 0 (choose 6 stop (choose 3 stop (last 11) stop) (last 3))
      (split 1 (last 8) stop)).
Definition tree := split 4 first second.

Definition code (xs:list nat) := trace 6 tree (fun i => nth i xs 0).
Definition distinguishes :=
  forallb (fun x => forallb (fun y =>
    negb (same (code x) (code y)) || same x y) columns) columns.

Lemma computed : distinguishes = true.
Proof. vm_compute. reflexivity. Qed.

Lemma injective x y :
  In x columns -> In y columns -> code x = code y -> x = y.
Proof.
  intros a b eq. pose proof computed as h. unfold distinguishes in h.
  rewrite forallb_forall in h. specialize (h x a).
  rewrite forallb_forall in h. specialize (h y b).
  rewrite (proj2 (same_exact _ _) eq) in h. exact (proj1 (same_exact _ _) h).
Qed.

Lemma readings e : admitted 3 e -> trace 6 tree (value e) = code (column e).
Proof.
  intro good. unfold code.
  enough (ext : forall n p f g, (forall i, f i = g i) -> trace n p f = trace n p g).
  { apply ext. intro i. exact (query i good). }
  induction n as [|n ih];intros [|i next] f g h;try reflexivity.
  cbn [trace]. rewrite h. f_equal. apply ih,h.
Qed.

Theorem separates u v : admitted 3 u -> admitted 3 v ->
  (trace 6 tree (value u) = trace 6 tree (value v) <-> vlevel_equiv u v).
Proof.
  intros hu hv. rewrite (readings hu),(readings hv). split.
  - intro same. exact (AdaptiveThree.reflect hu hv (injective (covered hu) (covered hv) same)).
  - intro eq. f_equal. apply map_ext. exact eq.
Qed.

Theorem correct : solves (compile 6 tree).
Proof.
  intros u v w a b c. rewrite simulate,follows,(separates a b),(separates a c).
  reflexivity.
Qed.

(** Check height even on continuations for unreachable replies. *)
Lemma dummy b n x : height b (constant n x).
Proof.
  induction n;[exact I|]. split;[constructor|intro;assumption].
Qed.

Lemma leaf b n : height b (compile n stop).
Proof. destruct n;apply dummy. Qed.

Lemma node b n i tail :
  Forall (fun x => x <= b) (nth i points []) ->
  (forall x, height b (compile n (tail x))) ->
  height b (compile (S n) (AdaptiveThreeTree.ask i tail)).
Proof.
  intros small all. split;[assumption|]. intros [[x y] z].
  destruct ((x =? y) && (x =? z));[apply all|apply dummy].
Qed.

Local Ltac certify :=
  repeat match goal with
  | |- height _ (compile _ stop) => apply leaf
  | |- height _ (compile _ (AdaptiveThreeTree.ask _ _)) =>
      apply node;[cbn;repeat constructor|intros [|[|?]];cbn [Nat.eqb]]
  end.

Theorem six : height 2 (compile 6 tree).
Proof.
  unfold tree,first,second,choose,last,AdaptiveThreeTree.split. certify.
Qed.

Theorem five : height 3 (compile 5 root).
Proof.
  unfold root,AdaptiveThreeTree.left,AdaptiveThreeTree.right,
    choose,last,AdaptiveThreeTree.split. certify.
Qed.

Print Assumptions computed.
Print Assumptions injective.
Print Assumptions readings.
Print Assumptions separates.
Print Assumptions correct.
Print Assumptions dummy.
Print Assumptions leaf.
Print Assumptions node.
Print Assumptions six.
Print Assumptions five.
