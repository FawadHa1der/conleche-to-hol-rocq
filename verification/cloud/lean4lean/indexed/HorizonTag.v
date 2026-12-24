(** Deciding opposite selectors with arbitrary surrounding declarations. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import BodyChecks SwitchKey ArrowReader ShapeBase DLeafAlgebra
  DLeafSimple DLeafDecide DLeafMachine Arrows AtomView AtomCost AtomAdmit.
From Joint Require LimitDecl LimitGate CrossBase ShapeCompare ShapeFrontSort
  ShapeCrossMiss MotiveUnder AtomCompare AtomMiss AtomInfer AtomCheck
  AtomBridge AtomProof AtomCongruence AtomEquality AtomPrice AtomRaw AtomDecision.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require HorizonBase HorizonLazy.

Section Transport.
Variable e : environment.
Hypothesis live : find_decl LimitDecl.nameB e = Some LimitGate.indB.
Definition conv g f := defeq_method (checker f e []) g.
Definition rec n := inference_only (checker (S (S n)) e []).

Definition inside g :=
  push_binding (push_binding (push_binding g (ESort one) None)
     (EBVar 0) None) (EBVar 1) None.

Lemma variables n g i j : HorizonLazy.pair (EBVar i) (EBVar j) ->
  conv (inside g) (S (S (S n))) (EBVar i) (EBVar j) = Accept false.
Proof.
  intro pair.
  pose proof (@HorizonLazy.stuck e live (rec n) (inside g) _ _ (S (S n)) (S (S n)) pair) as stall.
  inversion pair;subst;unfold conv;rewrite CrossBase.head_step_eq;unfold defeq_step;cbv zeta.
  all: match type of stall with ?lhs = _ => change ((p <- lhs ;;
       match p with
       | ConversionDone ok => Accept ok
       | ConversionStuck x y => core_finish_conversion (rec n) (S (S n)) e [] (inside g) x y
       end) = Accept false) end.
  all: now rewrite stall.
Qed.

Lemma peel g n a t u :
  core_alpha_eq (SwitchKey.lam a t) (SwitchKey.lam a u)=false -> core_alpha_eq a a=true ->
  conv g (S (S n)) (SwitchKey.lam a t) (SwitchKey.lam a u) =
  conv (push_binding g a None) (S n) t u.
Proof.
  intros miss hit. unfold conv. rewrite CrossBase.head_step_eq.
  unfold defeq_step,core_quick. rewrite miss.
  change (defeq_method (inference_only ?k)) with (defeq_method k).
  unfold SwitchKey.lam. rewrite (@CrossBase.defeq_alpha n e [] g a a hit).
  destruct (defeq_method (checker (S n) e []) (push_binding g a None) t u);reflexivity.
Qed.

Lemma selectors f g b :
  conv g f (branch_index b) (branch_index (negb b)) =
    if 6 <=? f then Accept false else Decline OutOfFuel.
Proof.
  destruct f as [|[|[|[|[|[|n]]]]]];destruct b;try reflexivity.
  all: unfold branch_index,LimitGate.selector;fold SwitchKey.lam;rewrite !peel by reflexivity.
  - exact (variables n g HorizonLazy.reverse).
  - exact (variables n g HorizonLazy.indices).
Qed.

Lemma typed n g b :
  infer_method (rec n) g (tag_type b) = Accept (ESort LZero).
Proof. exact (@HorizonBase.tag_infer e live b n false g). Qed.

Lemma tiny g b y :
  core_alpha_eq (tag_type b) y = false -> core_is_true y = false ->
  conv g 2 (tag_type b) y=Decline OutOfFuel.
Proof.
  intros miss sh. unfold conv. change 2 with (S 1). rewrite CrossBase.head_step_eq.
  unfold defeq_step,core_quick,core_true_shortcut. rewrite miss,sh.
  assert (i : infer_method (inference_only (checker 1 e [])) g (tag_type b) = Decline OutOfFuel).
  { exact (@HorizonBase.starved e live (fun _ => b) (leaf 0) g false). }
  unfold core_proof_irrel. now rewrite i.
Qed.

Lemma fallback n g b y :
  HorizonLazy.pair (tag_type b) y ->
  whnf_core_method (rec n) true g y = Accept y ->
  conv g (S (S (S n))) (tag_type b) y =
  core_compare_fallback (rec n) (S (S n)) e g (tag_type b) y.
Proof.
  intros pair head.
  assert (q : core_quick (rec n) (S (S n)) g (tag_type b) y = Accept None).
  { inversion pair;subst;try reflexivity;destruct b,c;try reflexivity;discriminate. }
  assert (s : core_true_shortcut (rec n) e g (tag_type b) y = Accept false).
  { inversion pair;subst;reflexivity. }
  assert (w : whnf_core_method (rec n) true g (tag_type b) = Accept (tag_type b))
    by exact (@HorizonBase.tag_core e live n true g b).
  assert (ir : core_proof_irrel (rec n) (S (S n)) g (tag_type b) y = Accept None).
  { unfold core_proof_irrel. now rewrite typed. }
  unfold conv. rewrite CrossBase.head_step_eq. unfold defeq_step. cbv zeta.
  fold (rec n). rewrite q,s,ir,w,head.
  cbn [Syntax.bind]. rewrite (@HorizonLazy.stuck e live (rec n) g _ _ (S (S n)) (S (S n)) pair).
  cbn [Syntax.bind].
  assert (finish : core_finish_conversion (rec n) (S (S n)) e [] g (tag_type b) y =
      compare_after_whnf (rec n) (S (S n)) e g (tag_type b) y).
  { inversion pair;subst;reflexivity. }
  rewrite finish. unfold compare_after_whnf.
  assert (ne : core_alpha_eq (tag_type b) y=false) by (inversion pair;subst;try reflexivity;destruct b,c;try reflexivity;discriminate).
  rewrite ne. now rewrite typed.
Qed.

Lemma mismatch f g b :
  conv g f (tag_type b) (tag_type (negb b)) =
    if 7 <=? f then Accept false else Decline OutOfFuel.
Proof.
  destruct f as [|[|[|n]]];[reflexivity|destruct b;reflexivity|apply tiny;destruct b;reflexivity|].
  rewrite fallback by (first [constructor|exact (@HorizonBase.tag_core e live n true g (negb b))]).
  unfold core_compare_fallback,core_unit_like. rewrite !HorizonLazy.eta by exact live.
  rewrite typed.
  assert (h : compare_heads (rec n) (S (S n)) e g (tag_type b) (tag_type (negb b)) =
      if 6 <=? S (S n) then Accept false else Decline OutOfFuel).
  { change ((ok <- conv g (S (S n)) (branch_index b) (branch_index (negb b)) ;;
             if ok then Accept true else Accept false) =
             if 6 <=? S (S n) then Accept false else Decline OutOfFuel).
    rewrite selectors. destruct (6 <=? S (S n));reflexivity. }
  rewrite h. change (7 <=? S (S (S n))) with (6 <=? S (S n)).
  destruct (6 <=? S (S n));reflexivity.
Qed.

Lemma cross f g b x y :
  conv g f (tag_type b) (HorizonLazy.prod x y) =
    if 3 <=? f then Accept false else Decline OutOfFuel.
Proof.
  destruct f as [|[|[|n]]];[reflexivity|reflexivity|apply tiny;reflexivity|].
  rewrite fallback by (first [constructor|reflexivity]).
  unfold core_compare_fallback,core_unit_like. rewrite HorizonLazy.eta by exact live.
  now rewrite typed.
Qed.
End Transport.

Print Assumptions variables.
Print Assumptions peel.
Print Assumptions selectors.
Print Assumptions tiny.
Print Assumptions fallback.
Print Assumptions mismatch.
Print Assumptions cross.
