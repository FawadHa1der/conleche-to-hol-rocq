(** From a convergent and persistent partial decision procedure to a
    constructive decision. The search runs through the natural numbers;
    it uses the verified termination theorem solely to prove that the
    search is total. No choice axiom is needed. *)
From Stdlib Require Import Logic.ConstructiveEpsilon.
From Joint Require Import StratDecSpec.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma settles_sound {r P n b} :
  Settles r P ->
  (forall i j c, r i = Some c -> i <= j -> r j = Some c) ->
  r n = Some b -> (b = true <-> P).
Proof.
  intros [a [k [run ok]]] mono h.
  pose proof (mono n (Nat.max n k) b h (Nat.le_max_l n k)) as same.
  rewrite (run _ (Nat.le_max_r n k)) in same. injection same as <-. exact ok.
Qed.

Definition has_answer {X} (r : nat -> option X) n :=
  match r n with Some _ => True | None => False end.

Definition has_answer_dec {X} (r : nat -> option X) n :
  {has_answer r n} + {~ has_answer r n}.
Proof. unfold has_answer. destruct (r n); [left|right]; tauto. Defined.

Definition search_answer {X} (r : nat -> option X) :
  (exists n, has_answer r n) -> {x : X | exists n, r n = Some x}.
Proof.
  intro terminates.
  destruct (constructive_indefinite_ground_description_nat
    (has_answer r) (has_answer_dec r) terminates) as [n done].
  unfold has_answer in done. destruct (r n) as [x|] eqn:h.
  - exists x. now exists n.
  - contradiction.
Defined.

Lemma settles_has_answer {r P} : Settles r P -> exists n, has_answer r n.
Proof.
  intros [b [k [run _]]]. exists k.
  unfold has_answer. rewrite (run _ (Nat.le_refl k)). exact I.
Qed.

Definition settles_dec {r P} :
  Settles r P ->
  (forall n m b, r n = Some b -> n <= m -> r m = Some b) ->
  {P} + {~ P}.
Proof.
  intros stable mono.
  destruct (search_answer (r:=r) (settles_has_answer stable)) as [b found].
  destruct b.
  - left. destruct found as [n h]. exact (proj1 (settles_sound stable mono h) eq_refl).
  - right. destruct found as [n h]. intro p.
    discriminate (proj2 (settles_sound stable mono h) p).
Defined.

Print Assumptions settles_sound.
Print Assumptions search_answer.
Print Assumptions settles_dec.
