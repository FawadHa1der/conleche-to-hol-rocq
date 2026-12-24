(** An adaptive test for equality of three depth-zero levels over
    three parameters. The budget is charged once per triple response.
    Each query reads an assignment by its index in AdaptiveThree.points. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel AdaptiveSupport AdaptiveTests AdaptiveThree.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive plan :=
| stop
| ask (index:nat) (next:nat -> plan).

Definition last k := ask k (fun _ => stop).
Definition split k a b := ask k (fun x => if x =? 0 then a else b).
Definition choose k a b c :=
  ask k (fun x => match x with 0 => a | 1 => b | _ => c end).

(** When the first coordinate is inactive, test its contribution
    with the second coordinate present. Otherwise test the second
    coordinate alone. Singleton assignments use 2 for the positive
    rank, so only their zero versus nonzero distinction matters. *)
Definition left :=
  choose 7
    (choose 5 stop (last 12) (choose 2 stop (last 10) stop))
    (split 0 (last 13) (choose 5 stop (last 9) stop))
    (split 0 (choose 3 stop (last 11) stop) (last 5)).
Definition right :=
  split 1
    (choose 8 stop
      (choose 2 (last 14) (last 10) stop)
      (choose 6 stop (last 11) (last 2)))
    (choose 6 stop
      (choose 3 stop (last 11) stop)
      (split 0 (last 3) stop)).
Definition root := split 4 left right.

Fixpoint trace fuel p (f:nat -> nat) :=
  match fuel,p with
  | S n,ask k next => let x := f k in x :: trace n (next x) f
  | _,_ => []
  end.

Definition code (xs:list nat) := trace 5 root (fun i => nth i xs 0).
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

Definition value e i := vlevel_eval (nth i points []) e.

Lemma readings e : admitted 3 e -> trace 5 root (value e) = code (column e).
Proof.
  intro good. unfold code.
  enough (ext : forall n p f g, (forall i, f i = g i) -> trace n p f = trace n p g).
  { apply ext. intro i. exact (query i good). }
  induction n as [|n ih];intros [|i next] f g h;try reflexivity.
  cbn [trace]. rewrite h. f_equal. apply ih,h.
Qed.

Theorem separates u v : admitted 3 u -> admitted 3 v ->
  (trace 5 root (value u) = trace 5 root (value v) <-> vlevel_equiv u v).
Proof.
  intros hu hv. rewrite (readings hu),(readings hv). split.
  - intro same. exact (AdaptiveThree.reflect hu hv (injective (covered hu) (covered hv) same)).
  - intro eq. f_equal. apply map_ext. exact eq.
Qed.

Fixpoint verify fuel p (oracle:list nat -> answers) :=
  match fuel,p with
  | S n,ask k next =>
      let '(x,y,z) := oracle (nth k points []) in
      (x =? y) && (x =? z) && verify n (next x) oracle
  | _,_ => true
  end.

Lemma follows fuel p v j w :
  verify fuel p (row v j w) = true <->
    trace fuel p (value v) = trace fuel p (value j) /\
    trace fuel p (value v) = trace fuel p (value w).
Proof.
  revert p. induction fuel as [|n ih];intros [|i next];try (cbn;tauto).
  cbn [verify trace row]. rewrite !andb_true_iff,!Nat.eqb_eq,ih.
  fold (value v i) (value j i) (value w i).
  split.
  - intros [[a b] [c d]]. rewrite <-a,<-b. split;f_equal;assumption.
  - intros [a b]. injection a as x y. injection b as z t.
    rewrite <-x in y. rewrite <-z in t. auto.
Qed.

Theorem correct v j w : admitted 3 v -> admitted 3 j -> admitted 3 w ->
  (verify 5 root (row v j w) = true <-> vlevel_equiv v j /\ vlevel_equiv v w).
Proof.
  intros a b c. rewrite follows,(separates a b),(separates a c). reflexivity.
Qed.

Print Assumptions computed.
Print Assumptions injective.
Print Assumptions readings.
Print Assumptions separates.
Print Assumptions follows.
Print Assumptions correct.
