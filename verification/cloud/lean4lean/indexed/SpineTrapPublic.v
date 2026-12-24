(** Public checks detect the changed middle domain, for exactly the
    same syntax as the indistinguishable raw observations. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy
  Primitives SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows BottomWorld BottomView BottomSelf PrefixMatchAlias
  BottomCompare BottomSelfRaw PrefixMatchBridge MotiveDeclHistory.
From Joint Require BottomAdmit BottomEntry BottomHistory BottomSelfBill BottomSelfPublic
  BottomRepair BottomCheck BottomDecision CrossBase ReferenceInfer ReferenceWhnf SpineInfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import SpineTrap.
From Joint Require AtomCost BottomCost SpineType SpineTrapRaw.

Definition price b (good:bool) :=
  let k := bill (D b) (D b) in
  if good then k else Nat.max k (5+L b).
Definition verdict b (good:bool) :=
  if good then AtomCost.returns (D b) else AtomCost.fails TypeMismatch.

Lemma cost b good :
  SpineInfer.cost (edges b good) [] (ident b) = (price b good,verdict b good).
Proof.
  pose proof (BottomSelfBill.positive (D b) (D b)) as pos.
  assert (eq : same (D b) (D b)=true) by (apply agrees;reflexivity).
  destruct (BottomSelfBill.double b) as [ne [_ [fee _]]]. fold (D b) in ne,fee.
  change (BottomCost.supplied (D b) (D b)
    (BottomCost.supplied (domain b good) (D b)
      (BottomCost.supplied (D b) (D b) (1,AtomCost.returns (D b)))) =
    (price b good,verdict b good)).
  destruct good;unfold price,verdict,domain;cbn [BottomCost.supplied fst snd];
    rewrite eq;cbn [BottomCost.supplied fst snd].
  - rewrite eq. cbn [BottomCost.supplied fst snd]. rewrite eq. f_equal. lia.
  - rewrite ne,fee. cbn [BottomCost.supplied fst snd]. f_equal. lia.
Qed.

Theorem infer_query b good f :
  infer f (table b good) [] empty_context (query b) =
    if S (price b good)<=?f then
      if good then Accept (paint (D b)) else Reject TypeMismatch
    else Decline OutOfFuel.
Proof.
  pose proof (@SpineInfer.inference (table b good) (edges b good) [] (ident b)
    f (found b good)) as pred.
  rewrite cost in pred. destruct good;exact pred.
Qed.

Theorem semantic b good tr E : certified (table b good) tr E ->
  (VExprWF E 0 [] (SpineInfer.readback (edges b good) (ident b)) <-> good=true).
Proof.
  intro state. pose proof (@SpineType.inference (table b good) tr E state
    (edges b good) [] (ident b) (S (price b good)) (found b good)) as iff.
  rewrite cost in iff. cbn [fst] in iff.
  change ((exists X, infer (S (price b good)) (table b good) [] empty_context (query b)=Accept X)
    <-> S (price b good)<=S (price b good) /\
      VExprWF E 0 [] (SpineInfer.readback (edges b good) (ident b))) in iff.
  rewrite infer_query,Nat.leb_refl in iff. split.
  - intro ok. destruct (proj2 iff (conj (Nat.le_refl _) ok)) as [X eq].
    destruct good;[reflexivity|discriminate].
  - intro yes. apply iff. rewrite yes. now eexists.
Qed.

Definition response b (good:bool) f :=
  if good then if repair b<=?f then Accept tt else Decline OutOfFuel
  else if S (price b false)<=?f then Reject TypeMismatch else Decline OutOfFuel.

Theorem public b good f :
  check_defeq f (table b good) [] empty_context (query b) (body (ident b))=response b good f /\
  check_defeq f (table b good) [] empty_context (body (ident b)) (query b)=response b good f.
Proof.
  destruct (SpineTrapRaw.conversion b good empty_context f) as [lr rl].
  unfold check_defeq. rewrite infer_query.
  pose proof (BottomRepair.ident_type (table b good) [] b f) as seed.
  change (ctx []) with empty_context in seed. rewrite seed. fold (D b).
  pose proof (BottomSelfBill.positive (D b) (D b)) as pos.
  assert (lo:2<=S (price b good)) by (unfold price;destruct good;lia).
  destruct good.
  - assert (lo':S (price b true)<=repair b) by (unfold price,repair;fold (D b);lia).
    destruct (Nat.leb_spec (S (price b true)) f),(Nat.leb_spec 2 f);try lia.
    + cbn [Syntax.bind]. rewrite BottomCheck.conversion,(proj2 (agrees _ _) eq_refl).
      rewrite (proj2 (Nat.leb_le (bill (D b) (D b)) f) ltac:(unfold price in *;lia)).
      cbn [Syntax.bind require]. rewrite lr,rl.
      unfold response. destruct (repair b<=?f);split;reflexivity.
    + unfold response. rewrite (proj2 (Nat.leb_gt (repair b) f) ltac:(lia));split;reflexivity.
    + unfold response. rewrite (proj2 (Nat.leb_gt (repair b) f) ltac:(lia));split;reflexivity.
  - unfold response. destruct (Nat.leb_spec (S (price b false)) f),(Nat.leb_spec 2 f);
      try lia;split;reflexivity.
Qed.

Print Assumptions cost.
Print Assumptions infer_query.
Print Assumptions semantic.
Print Assumptions public.
