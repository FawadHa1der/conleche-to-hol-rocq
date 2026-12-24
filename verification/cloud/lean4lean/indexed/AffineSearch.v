(** Search for a row and a valuation witnessing an individual cut
    (Some b) or escape (None). A witness contains the zero-based row
    index and exactly one coordinate per declared universe slot. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import MultiDecl FlexDecl SharedDecl SharedLevel SharedSearch
  AffineGuard AffineBox.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition query := option nat.
Definition token := (nat * list nat)%type.

Definition cap (q:query) u v :=
  match q with Some b => S b | None => S (jump u v) end.
Definition budget (q:query) u :=
  match q with Some b => b | None => S (depth u) end.
Definition holds (q:query) u v xs :=
  match q with Some b => leap u v b xs | None => gap u v xs end.
Definition test (q:query) u v xs :=
  let x := vlevel_eval xs u in let y := vlevel_eval xs v in
  match q with Some b => (x <=? b) && (b <? y) | None => x + depth v <? y end.

Definition compact d q u v xs :=
  length xs = d /\ Forall (fun x => x <= cap q u v) xs.
Definition check_row d q u v xs :=
  (length xs =? d) && forallb (fun x => x <=? cap q u v) xs && test q u v xs.

Definition choose d q u v :=
  find (test q u v) (candidates d (cap q u v) u (budget q u)).

Lemma test_exact q u v xs : test q u v xs = true <-> holds q u v xs.
Proof.
  destruct q; unfold test, holds, leap, gap;
    now rewrite ?andb_true_iff, ?Nat.leb_le, Nat.ltb_lt.
Qed.

Lemma check_row_exact d q u v xs : check_row d q u v xs = true <->
  compact d q u v xs /\ holds q u v xs.
Proof.
  unfold check_row,compact. rewrite !andb_true_iff,Nat.eqb_eq,test_exact,
    forallb_forall,Forall_forall.
  split; intros [[e f] h]; repeat split;try exact e;try exact h;
    intros x m; apply Nat.leb_le, f, m.
Qed.

Lemma found d q u v xs : choose d q u v = Some xs -> check_row d q u v xs = true.
Proof.
  intro e. apply find_some in e as [m h].
  apply check_row_exact. exact (conj (candidate_bound m) (proj1 (test_exact _ _ _ _) h)).
Qed.

Lemma missed d q u v :
  vlevel_wf d v -> choose d q u v = None -> forall xs, ~ holds q u v xs.
Proof.
  intros w e xs h. unfold choose in e.
  assert (a : exists ys, In ys (candidates d (cap q u v) u (budget q u)) /\ holds q u v ys).
  { destruct q as [b|]; [exact (leap_corner w h)|exact (gap_corner w h)]. }
  destruct a as [ys [m t]]. apply test_exact in t.
  pose proof (find_none _ _ e _ m). congruence.
Qed.

Definition verify (J:ranks) (K:width) (rs:list entry) q (t:token) :=
  match nth_error rs (fst t) with
  | Some (n,v) => check_row (S (K n)) q (J n) v (snd t)
  | None => false
  end.

Definition lift (t:token) : token := (S (fst t),snd t).
Fixpoint search (J:ranks) (K:width) (rs:list entry) q : option token :=
  match rs with
  | [] => None
  | (n,v)::tail =>
      match choose (S (K n)) q (J n) v with
      | Some xs => Some (0,xs)
      | None => option_map lift (search J K tail q)
      end
  end.

Theorem search_verified J K rs q t :
  search J K rs q = Some t -> verify J K rs q t = true.
Proof.
  revert t. induction rs as [|[n v] rs ih]; intros t e; cbn [search] in e; try discriminate.
  destruct (choose (S (K n)) q (J n) v) as [xs|] eqn:p.
  - injection e as <-. exact (found p).
  - destruct (search J K rs q) as [y|] eqn:k; [|discriminate].
    injection e as <-. exact (ih y eq_refl).
Qed.

Theorem verify_exact J K rs q i xs :
  verify J K rs q (i,xs) = true <->
  exists n v, nth_error rs i = Some (n,v) /\
    compact (S (K n)) q (J n) v xs /\ holds q (J n) v xs.
Proof.
  unfold verify. cbn [fst snd]. destruct (nth_error rs i) as [[n v]|].
  - rewrite check_row_exact. split; [intro;now exists n,v|].
    intros [k [u [p h]]]. injection p as <- <-. exact h.
  - split; [discriminate|]. intros [n [v [p _]]]. discriminate.
Qed.

Lemma verified_witness J K rs q t :
  verify J K rs q t = true -> witness J rs (holds q).
Proof.
  destruct t as [i xs]. rewrite verify_exact.
  intros [n [v [e [_ h]]]]. exists n,v,xs. split; [exact (nth_error_In _ _ e)|exact h].
Qed.

Lemma no_witness J K rs q :
  (forall n v, In (n,v) rs -> vlevel_wf (S (K n)) v) ->
  search J K rs q = None -> ~ witness J rs (holds q).
Proof.
  induction rs as [|[n v] rs ih]; intros wf e [k [u [xs [m h]]]].
  - inversion m.
  - cbn [search] in e.
    destruct (choose (S (K n)) q (J n) v) eqn:found; [discriminate|].
    destruct m as [p|m].
    + injection p as <- <-. exact (missed (wf n v (or_introl eq_refl)) found h).
    + apply ih.
      * intros l w a. apply wf. now right.
      * destruct (search J K rs q); [discriminate|reflexivity].
      * now exists k,u,xs.
Qed.

Definition yes {A:Type} (o:option A) := match o with Some _ => true | None => false end.
Definition answer J K rs q := yes (search J K rs q).
Definition original J K rs q :=
  match q with Some b => crossb J K rs b | None => escapeb J K rs end.

Section Correct.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).

Theorem answer_exact q :
  answer J K rs q = true <-> witness J rs (holds q).
Proof.
  unfold answer. destruct (search J K rs q) as [t|] eqn:g.
  - split; [intro;exact (verified_witness (search_verified g))|reflexivity].
  - split; [discriminate|intro h]. exfalso.
    exact (no_witness (fun n v p => proj2 (proj2 ok n v p)) g h).
Qed.

Theorem answer_same q : answer J K rs q = original J K rs q.
Proof.
  assert (e : answer J K rs q = true <-> original J K rs q = true).
  { rewrite answer_exact. destruct q as [b|].
    - exact (iff_sym (cross_spec ok b)).
    - exact (iff_sym (escape_spec ok)). }
  destruct (answer J K rs q),(original J K rs q); intuition congruence.
Qed.
End Correct.

Print Assumptions test_exact.
Print Assumptions check_row_exact.
Print Assumptions found.
Print Assumptions missed.
Print Assumptions search_verified.
Print Assumptions verify_exact.
Print Assumptions verified_witness.
Print Assumptions no_witness.
Print Assumptions answer_exact.
Print Assumptions answer_same.
