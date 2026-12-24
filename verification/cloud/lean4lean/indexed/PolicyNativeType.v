From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  Primitives SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows BottomWorld BottomView BottomSelf PrefixMatchAlias
  BottomCompare PrefixMatchBridge MotiveDeclHistory.
From Joint Require BottomAdmit BottomEntry BottomHistory BottomSelfBill BottomSelfPublic
  BottomCheck BottomDecision BottomInfer CrossBase ReferenceInfer ReferenceWhnf
  ReferencePublic PolicyHead.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import PolicyNative.
From Joint Require AtomCost BottomCost ReferenceType.

Theorem infer_named b d g f :
  infer f (table b d) [] g (applied d) =
  if BottomSelfPublic.bind_fuel b<=?f then Accept (paint (D b)) else Decline OutOfFuel.
Proof.
  destruct f as [|n];[reflexivity|].
  change ((ty <- BottomInfer.step (table b d) n g (ReferenceInfer.ref (hook d)) ;;
      BottomInfer.use (table b d) n g ty (ReferenceInfer.ref arg)) =
      if bill (D b) (D b)<=?n then Accept (paint (D b)) else Decline OutOfFuel).
  unfold BottomInfer.step at 1.
  rewrite (@ReferenceInfer.lookup _ _ _ _ _ n g true (op b d)).
  cbn [Syntax.bind]. unfold BottomInfer.use.
  destruct n as [|n].
  - rewrite (proj2 (Nat.leb_gt _ 0) (BottomSelfBill.positive (D b) (D b))). reflexivity.
  - change (paint (D (D b))) with (EPi NameAnon BDefault (paint (D b)) (paint (D b))).
    rewrite CrossBase.whnf_pi. cbn [Syntax.bind]. unfold BottomInfer.step.
    rewrite (@ReferenceInfer.lookup _ _ _ _ _ (S n) g true (seed b d)). cbn [Syntax.bind].
    unfold application_type_defeq. cbn [ReferenceInfer.ref is_eager_reduce_argument].
    pose proof (BottomCompare.compare (table b d) (D b) (D b) (S n) g) as cmp.
    unfold BottomCompare.conv in cmp. rewrite cmp,(proj2 (agrees _ _) eq_refl).
    unfold instantiate. rewrite BottomView.subst.
    destruct (bill (D b) (D b)<=?S n);reflexivity.
Qed.

Theorem infer_inline b d f :
  infer f (table b d) [] empty_context (inline b d)=
  if BottomSelfPublic.bind_fuel b<=?f then Accept (paint (D b)) else Decline OutOfFuel.
Proof.
  change (inline b d) with (ReferencePublic.call (hook d) (ident b)).
  change empty_context with (ctx []).
  rewrite (@ReferencePublic.infer_result _ _ _ (D b) (D b) _ (op b d) [] (ident b) f).
  change ((if S (Nat.max 1 (Nat.max 1 (bill (D b) (D b)))) <=? f then
    BottomCost.outcome (if same (D b) (D b) then AtomCost.returns (D b) else AtomCost.fails TypeMismatch)
  else Decline OutOfFuel) = if S (bill (D b) (D b))<=?f then Accept (paint (D b)) else Decline OutOfFuel).
  rewrite (proj2 (agrees _ _) eq_refl). pose proof (BottomSelfBill.positive (D b) (D b)).
  replace (Nat.max 1 (Nat.max 1 (bill (D b) (D b)))) with (bill (D b) (D b)) by lia. reflexivity.
Qed.

Theorem check_both b d f :
  check f (table b d) [] empty_context (applied d) (paint (D b)) =
    (if BottomSelfPublic.bind_fuel b<=?f then Accept tt else Decline OutOfFuel) /\
  check f (table b d) [] empty_context (inline b d) (paint (D b)) =
    if BottomSelfPublic.bind_fuel b<=?f then Accept tt else Decline OutOfFuel.
Proof.
  unfold check. rewrite !BottomCheck.sort,infer_named,infer_inline.
  unfold BottomSelfPublic.bind_fuel. fold (D b).
  pose proof (BottomSelfBill.positive (D b) (D b)).
  destruct (Nat.leb_spec 2 f),(Nat.leb_spec (S (bill (D b) (D b))) f);
    try lia;try (split;reflexivity).
  cbn [Syntax.bind]. rewrite BottomCheck.conversion,(proj2 (agrees _ _) eq_refl).
  destruct (Nat.leb_spec (bill (D b) (D b)) f);[split;reflexivity|lia].
Qed.

Theorem semantic b d tr E : certified (table b d) tr E ->
  VIsDefEqU E 0 [] (VApp (VConst (hook d) []) (VConst arg []))
                    (ReferenceType.invoke (hook d) (ident b)).
Proof.
  intro state. pose proof (VEnvDeclsWF_to_VEnvWF (history state)) as wf.
  pose proof (@ReferencePublic.operator _ _ _ (D b) (D b) _ (op b d) tr E state []) as fn.
  pose proof (@ReferencePublic.operator _ _ _ b b _ (seed b d) tr E state []) as a.
  exists (A (D b)). apply (VDF_proofIrrel (formed wf 0 _ (D b))).
  - rewrite fork in fn. pose proof (VHasType_app fn a) as app. rewrite BottomWorld.fixed in app. exact app.
  - apply (@ReferenceType.apply_arg E wf (safe state) 0 [] (hook d) (D b) (D b) fn (ident b)).
    reflexivity.
Qed.

Print Assumptions infer_named.
Print Assumptions infer_inline.
Print Assumptions check_both.
Print Assumptions semantic.
