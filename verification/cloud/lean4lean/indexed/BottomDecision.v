(** The source computation predicts the complete public result at
    every fuel, including the first error for an invalid program. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import ShapeBase ArrowReader DLeafSimple DLeafAlgebra Arrows BottomWorld.
From Joint Require AtomView CrossBase AtomProof DLeafDecide BottomLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomView.
From Joint Require ShapeCrossMiss.
From Joint Require BottomCross BottomCompare.
From Joint Require Import AtomCost.
From Joint Require Import BottomCost.
From Joint Require BottomInfer.
From Joint Require BottomCheck BottomRaw.

Definition assess t u (x y:sample) : nat * result unit :=
  let first := S (fst x) in
  let both := Nat.max first (S (fst y)) in
  match snd x,snd y with
  | fails e,_ => (first,Reject e)
  | returns _,fails e => (both,Reject e)
  | returns a,returns b =>
    let types := Nat.max both (BottomCompare.bill a b) in
    if BottomCompare.same a b then (Nat.max types (BottomRaw.price t u a),Accept tt)
    else (types,Reject TypeMismatch)
  end.

Definition forecast G t u :=
  assess t u (analyze G t) (analyze G u).

Lemma budget m n f :
  (Nat.max m n <=? f) = ((m <=? f) && (n <=? f)).
Proof.
  destruct (Nat.leb_spec (Nat.max m n) f),(Nat.leb_spec m f),(Nat.leb_spec n f);try lia;reflexivity.
Qed.

Definition test env G t u f := check_defeq f env [] (ctx G) (body t) (body u).

Theorem public env G t u f :
  test env G t u f =
  if fst (forecast G t u) <=? f then snd (forecast G t u) else Decline OutOfFuel.
Proof.
  pose proof (BottomCost.source G t) as first.
  pose proof (BottomCost.source G u) as second.
  unfold test,check_defeq,forecast,assess.
  rewrite !BottomInfer.public.
  destruct (analyze G t) as [m [a|e]],(analyze G u) as [n [b|d]];
    cbn [meaning fst snd] in *;try rewrite !budget;
    destruct (S m <=? f) eqn:l,(S n <=? f) eqn:r;try reflexivity;
    destruct (BottomCompare.same a b) eqn:out;cbn [fst snd];rewrite !budget,l,r;try reflexivity.
  - cbn [outcome Syntax.bind]. rewrite BottomCheck.conversion,out.
    destruct (BottomCompare.bill a b <=? f);[|reflexivity].
    apply BottomCompare.agrees in out.
    assert (lt : typed (compatible bit) G t a) by (apply AtomProof.of_synth;now symmetry).
    assert (rt : typed (compatible bit) G u a) by (apply AtomProof.of_synth;now rewrite out).
    pose proof (@BottomRaw.public env G t u a f lt rt) as raw.
    cbn [Syntax.bind require]. rewrite raw. destruct (BottomRaw.price t u a <=? f);reflexivity.
  - cbn [outcome Syntax.bind]. rewrite BottomCheck.conversion,out.
    destruct (BottomCompare.bill a b <=? f);reflexivity.
Qed.

Lemma final G t u :
  snd (forecast G t u) = Accept tt \/ exists e, snd (forecast G t u) = Reject e.
Proof.
  unfold forecast,assess.
  destruct (analyze G t) as [m [a|e]],(analyze G u) as [n [b|d]];
    cbn [fst snd];try (right;eexists;reflexivity).
  destruct (BottomCompare.same a b);[left;reflexivity|right;eexists;reflexivity].
Qed.

Theorem timeout env G t u f :
  test env G t u f=Decline OutOfFuel <-> f < fst (forecast G t u).
Proof.
  rewrite public. destruct (Nat.leb_spec (fst (forecast G t u)) f).
  - destruct (final G t u) as [yes|[e no]];[rewrite yes|rewrite no];split;intro;try discriminate;lia.
  - intuition.
Qed.

Lemma answer_ok G t u : snd (forecast G t u)=Accept tt <-> DLeafDecide.compare bit G t u=true.
Proof.
  unfold forecast,assess,DLeafDecide.compare. rewrite <-!BottomCost.source.
  destruct (analyze G t) as [m [a|e]],(analyze G u) as [n [b|d]];
    cbn [meaning fst snd];try (split;discriminate).
  destruct (DLeafDecide.eq_formula (classify bit a) (classify bit b)) as [yes|no].
  - apply BottomCompare.agrees in yes. rewrite yes. split;reflexivity.
  - destruct (BottomCompare.same a b) eqn:h;[apply BottomCompare.agrees in h;contradiction|].
    split;discriminate.
Qed.

Theorem accepted env G t u f :
  test env G t u f=Accept tt <->
  fst (forecast G t u)<=f /\ DLeafDecide.compare bit G t u=true.
Proof.
  rewrite public,<-answer_ok. destruct (Nat.leb_spec (fst (forecast G t u)) f).
  - intuition.
  - split;[discriminate|intros [bad _];lia].
Qed.

Print Assumptions answer_ok.

Print Assumptions public.
Print Assumptions final.
Print Assumptions timeout.
Print Assumptions accepted.
