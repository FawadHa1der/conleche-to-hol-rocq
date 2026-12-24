(** A single first decisive fuel and terminal answer, including
    the first rejection on untypable inputs. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import BodyChecks SwitchKey ArrowReader ShapeBase DLeafAlgebra
  DLeafSimple DLeafDecide DLeafMachine Arrows.
From Joint Require ShapeCompare ShapeCrossMiss ShapeFrontSort MotiveUnder CrossBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import AtomView.
From Joint Require AtomMiss.
From Joint Require AtomCompare.
From Joint Require Import AtomCost.
From Joint Require Import AtomInfer PrefixMatchBridge PrefixMatchStream LabelledProgram
  CallReader PrefixMatchAlias MotiveDeclHistory.
From Joint Require GateAdmit ShapeLevel MotiveDeclOpaque.
From Joint Require AtomCheck.
From Joint Require Import Universal AtomAdmit.
From Joint Require AtomBridge.
From Joint Require AtomProof.
From Joint Require AtomCongruence.

From Joint Require AtomEquality.
From Joint Require Import AtomPrice.
From Joint Require AtomRaw AtomTight.

Section Labels.
Variable bit : nat -> bool.

Definition assess t u (x y:sample) : nat * result unit :=
  let first := S (fst x) in
  let both := Nat.max first (S (fst y)) in
  match snd x,snd y with
  | fails e,_ => (first,Reject e)
  | returns _,fails e => (both,Reject e)
  | returns a,returns b =>
    let types := Nat.max both (AtomCompare.bill bit a b) in
    if AtomCompare.same bit a b then (Nat.max types (price bit t u a),Accept tt)
    else (types,Reject TypeMismatch)
  end.

Definition forecast G t u :=
  assess t u (analyze bit G t) (analyze bit G u).

Lemma budget m n f :
  (Nat.max m n <=? f) = ((m <=? f) && (n <=? f)).
Proof.
  destruct (Nat.leb_spec (Nat.max m n) f),(Nat.leb_spec m f),(Nat.leb_spec n f);try lia;reflexivity.
Qed.

Theorem public G t u f :
  AtomEquality.test bit G t u f =
  if fst (forecast G t u) <=? f then snd (forecast G t u) else Decline OutOfFuel.
Proof.
  pose proof (AtomCost.source bit G t) as first.
  pose proof (AtomCost.source bit G u) as second.
  unfold AtomEquality.test,check_defeq,body,forecast,assess.
  rewrite !AtomInfer.public.
  destruct (analyze bit G t) as [m [a|e]],(analyze bit G u) as [n [b|d]];
    cbn [meaning fst snd] in *;try rewrite !budget;
    destruct (S m <=? f) eqn:l,(S n <=? f) eqn:r;try reflexivity;
    destruct (AtomCompare.same bit a b) eqn:out;cbn [fst snd];rewrite !budget,l,r;try reflexivity.
  - cbn [outcome Syntax.bind]. rewrite AtomCheck.conversion,out.
    destruct (AtomCompare.bill bit a b <=? f);[|reflexivity].
    apply AtomCompare.agrees in out.
    assert (lt : typed (compatible bit) G t a) by (apply AtomProof.of_synth;now symmetry).
    assert (rt : typed (compatible bit) G u a) by (apply AtomProof.of_synth;now rewrite out).
    pose proof (@AtomRaw.public bit G t u a f lt rt) as raw. unfold body,gate in raw.
    cbn [Syntax.bind require]. rewrite raw. destruct (price bit t u a <=? f);reflexivity.
  - cbn [outcome Syntax.bind]. rewrite AtomCheck.conversion,out.
    destruct (AtomCompare.bill bit a b <=? f);reflexivity.
Qed.

Lemma final G t u :
  snd (forecast G t u) = Accept tt \/ exists e, snd (forecast G t u) = Reject e.
Proof.
  unfold forecast,assess.
  destruct (analyze bit G t) as [m [a|e]],(analyze bit G u) as [n [b|d]];
    cbn [fst snd];try (right;eexists;reflexivity).
  destruct (AtomCompare.same bit a b);[left;reflexivity|right;eexists;reflexivity].
Qed.

Theorem timeout G t u f :
  AtomEquality.test bit G t u f=Decline OutOfFuel <-> f < fst (forecast G t u).
Proof.
  rewrite public. destruct (Nat.leb_spec (fst (forecast G t u)) f).
  - destruct (final G t u) as [yes|[e no]];[rewrite yes|rewrite no];split;intro;try discriminate;lia.
  - intuition.
Qed.

Theorem accepted G t u f :
  AtomEquality.test bit G t u f=Accept tt <->
  fst (forecast G t u)<=f /\ DLeafDecide.compare bit G t u=true.
Proof.
  split.
  - intro yes. split;[|now apply AtomEquality.reflect in yes].
    rewrite public in yes. destruct (Nat.leb_spec (fst (forecast G t u)) f);[assumption|discriminate].
  - intros [le eq]. pose (k:=Nat.max f (AtomEquality.limit bit G t u)).
    pose proof (@AtomEquality.complete bit G t u k ltac:(unfold k;lia) eq) as late.
    rewrite public in *. rewrite (proj2 (Nat.leb_le _ _) le).
    rewrite (proj2 (Nat.leb_le (fst (forecast G t u)) k) ltac:(unfold k;lia)) in late. exact late.
Qed.

End Labels.

Print Assumptions public.
Print Assumptions final.
Print Assumptions timeout.
Print Assumptions accepted.
