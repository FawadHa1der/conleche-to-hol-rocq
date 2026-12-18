(** Lossless semantic transport for all ConLeche levels, including
    hierarchical names and lists of arbitrary naturals. Tags only encode
    constructors. No claim about a byte format or kernel name interning. *)
From Stdlib Require Import List Arith NArith Strings.String Lia.
From LeanPort Require Syntax Universes UniverseSoundness.
From ConLeche Require Import Syntax LevelCompare.
From Joint Require Import AtomComplete GuardInvariant LevelDecision.
Import ListNotations UniverseCompare.
Module LP := LeanPort.Syntax.
Module LU := LeanPort.Universes.
Unset Implicit Arguments.

Fixpoint pack (a : LP.name) (s : list nat) : LP.name :=
  match s with
  | [] => a
  | x :: xs => LP.NameNum (pack a xs) (N.of_nat x)
  end.

Fixpoint encode (n : Name) : LP.name :=
  match n with
  | NAnon => LP.NameAnon
  | NStr p xs => LP.NameStr (pack (encode p) xs) ""%string
  | NNum p x => LP.NameStr (LP.NameNum (encode p) (N.of_nat x)) "n"%string
  end.

Fixpoint decode (n : LP.name) : Name * list nat :=
  match n with
  | LP.NameAnon => (NAnon, [])
  | LP.NameNum p x => let '(a,xs) := decode p in (a, N.to_nat x :: xs)
  | LP.NameStr p tag =>
      let '(a,xs) := decode p in
      match tag with
      | EmptyString => (NStr a xs, [])
      | String _ _ => (NNum a (hd 0 xs), [])
      end
  end.

Lemma unpack b a xs :
  decode b = (a,[]) -> decode (pack b xs) = (a,xs).
Proof.
  intro h. induction xs as [|x xs ih]; [exact h|].
  cbn [pack decode]. now rewrite ih, Nat2N.id.
Qed.

Theorem round_trip n : decode (encode n) = (n,[]).
Proof.
  induction n as [|p ih xs|p ih x]; cbn [encode decode]; [reflexivity| |].
  - now rewrite (unpack _ _ _ ih).
  - rewrite ih. cbn [hd]. now rewrite Nat2N.id.
Qed.

Fixpoint translate (u : Level) : LP.level :=
  match u with
  | LZero => LP.LZero
  | LSucc a => LP.LSucc (translate a)
  | LMax a b => LP.LMax (translate a) (translate b)
  | LIMax a b => LP.LIMax (translate a) (translate b)
  | LParam n => LP.LParam (encode n)
  end.

Lemma meta_free u : LP.level_has_meta (translate u) = false.
Proof.
  induction u; cbn [translate LP.level_has_meta]; try reflexivity; try assumption;
    now rewrite IHu1, IHu2.
Qed.

Theorem exchange rho phi u :
  (forall n, rho (encode n) = phi n) ->
  LU.level_eval rho (translate u) = Level_eval phi u.
Proof.
  intro h. induction u; cbn [translate LU.level_eval Level_eval].
  - reflexivity.
  - now rewrite IHu.
  - now rewrite IHu1, IHu2.
  - rewrite IHu1, IHu2. unfold SetTheory.imaxNat.
    destruct (Level_eval phi u2); reflexivity.
  - apply h.
Qed.

Definition budget u v :=
  Nat.max (UniverseSoundness.level_nodes (translate u)) (UniverseSoundness.level_nodes (translate v)).
Definition depth u v := Nat.max (succ_depth (translate u)) (succ_depth (translate v)).
Definition decide (u v : Level) := LU.level_equiv (budget u v) (translate u) (translate v).

Theorem decision_total u v : exists b, decide u v = LP.Accept b.
Proof.
  exact (proj2 (UniverseSoundness.level_comparisons_sufficient_fuel _ _ _
    (meta_free u) (meta_free v) (Nat.le_refl _))).
Qed.

Theorem decision_exact u v :
  decide u v = LP.Accept true <-> forall rho, Level_eval rho u = Level_eval rho v.
Proof.
  unfold decide. rewrite (exact_equality _ _ _ (meta_free u) (meta_free v) (Nat.le_refl _)).
  split.
  - intros h phi. set (rho := fun x => phi (fst (decode x))).
    assert (env : forall n, rho (encode n) = phi n).
    { intro n. unfold rho. now rewrite round_trip. }
    now rewrite <- (exchange _ _ u env), <- (exchange _ _ v env).
  - intros h rho. rewrite (exchange rho (fun n => rho (encode n)) u (fun _ => eq_refl)).
    rewrite (exchange rho (fun n => rho (encode n)) v (fun _ => eq_refl)). apply h.
Qed.

Definition witness (u v : Level) : Name -> nat :=
  match counterexample (budget u v) (translate u) (translate v) with
  | Some a => fun x => probe a (depth u v) (encode x)
  | None => fun _ => 0
  end.

Theorem decision_negative u v :
  decide u v = LP.Accept false ->
  Level_eval (witness u v) u <> Level_eval (witness u v) v.
Proof.
  intro test. destruct (negative_witness _ _ _ (depth u v) test (Nat.le_refl _))
    as [a [ha ne]].
  unfold witness. rewrite ha. intro h. apply ne.
  rewrite (exchange _ _ u (fun _ => eq_refl)), (exchange _ _ v (fun _ => eq_refl)).
  exact h.
Qed.

Theorem sparse_witness u v :
  (forall n, witness u v n = 0 \/ witness u v n = 1 \/ witness u v n = depth u v + 2) /\
  (forall n m, 1 < witness u v n -> 1 < witness u v m -> n = m).
Proof.
  unfold witness. destruct (counterexample _ _ _) as [a|].
  - split; [intro; apply probe_range|].
    intros n m hn hm.
    pose proof (proj2 (probe_sparse a (depth u v)) _ _ hn hm) as e.
    apply (f_equal decode) in e. rewrite !round_trip in e. congruence.
  - split; intros; auto; lia.
Qed.

Theorem con_success u v : isEquiv u v = Some true -> decide u v = LP.Accept true.
Proof. intro h. apply decision_exact. exact (@isEquiv_sound _ _ h). Qed.

Theorem con_zero u :
  isEquiv u LZero = Some true <-> decide u LZero = LP.Accept true.
Proof.
  split; [apply con_success|]. rewrite decision_exact. intro h.
  apply isEquiv_zero_iff. apply simplify_zero_iff. exact (h (fun _ => 1)).
Qed.

Print Assumptions round_trip.
Print Assumptions exchange.
Print Assumptions decision_total.
Print Assumptions decision_exact.
Print Assumptions decision_negative.
Print Assumptions sparse_witness.
Print Assumptions con_success.
Print Assumptions con_zero.
