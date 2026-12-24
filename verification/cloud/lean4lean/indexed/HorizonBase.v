(** A singleton lookup suffices for sorting and reducing ordinary fibres. *)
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

Lemma base : find_decl LimitDecl.nameB ds = Some LimitGate.indB.
Proof. reflexivity. Qed.
Section Transport.
Variable e : environment.
Hypothesis live : find_decl LimitDecl.nameB e = Some LimitGate.indB.

Lemma tag_infer b n mode g :
  infer_step (checker (S n) e []) (S n) e [] mode g (tag_type b) = Accept (ESort LZero).
Proof.
  unfold tag_type. cbn [infer_step]. unfold get_constant. rewrite live.
  destruct b,mode;reflexivity.
Qed.

Lemma tag_core n cheap g b :
  whnf_core_method (checker (S (S n)) e []) cheap g (tag_type b)=Accept (tag_type b).
Proof.
  change (whnf_core_step (checker (S n) e []) (S n) e [] cheap g (tag_type b) = Accept (tag_type b)).
  unfold tag_type,whnf_core_step. cbn [core_spine].
  change (whnf_core_method (checker (S n) e []) cheap g (EConst LimitDecl.nameB [one]))
    with (whnf_core_step (checker n e []) n e [] false g (EConst LimitDecl.nameB [one])).
  unfold whnf_core_step,get_constant. rewrite live. cbn [Syntax.bind LimitGate.indB decl_kind_of decl_params require Nat.eqb length check_levels check_level one level_has_meta level_wf].
  unfold core_reduce_quotient,core_reduce_recursor. cbn [core_spine core_apps fold_left]. rewrite live. reflexivity.
Qed.

Lemma tag_head b n g : whnf_method (checker (S (S n)) e []) g (tag_type b) = Accept (tag_type b).
Proof.
  apply CrossBase.once;try reflexivity;try discriminate.
  - exact (tag_core n false g b).
  - unfold tag_type,core_unfold,get_constant. cbn [core_spine]. now rewrite live.
Qed.

Variable bit : nat -> bool.

Lemma sorted a n mode g :
  infer_step (checker (S n) e []) (S n) e [] mode g (paint bit a) =
  Accept (ESort (univ (shape a))).
Proof.
  revert g. induction a as [i|a ia b ib];intro g;[apply tag_infer|].
  cbn [paint shape infer_step univ]. rewrite ia. cbn [Syntax.bind].
  rewrite CrossBase.whnf_sort by apply ShapeFrontSort.checked. cbn [Syntax.bind].
  rewrite ib. cbn [Syntax.bind].
  rewrite CrossBase.whnf_sort by apply ShapeFrontSort.checked. reflexivity.
Qed.

Lemma starved a g mode :
  infer_step (checker 0 e []) 0 e [] mode g (paint bit a) = Decline OutOfFuel.
Proof.
  induction a as [i|a ia b ib].
  - cbn [paint tag_type infer_step]. unfold get_constant. now rewrite live.
  - cbn [paint infer_step]. now rewrite ia.
Qed.

Lemma supported a : core_supported e (paint bit a)=true.
Proof.
  induction a as [i|a ia b ib];[reflexivity|].
  cbn [paint core_supported]. now rewrite ia,ib.
Qed.

Lemma header a f g :
  infer f e [] g (paint bit a) =
    if 2 <=? f then Accept (ESort (univ (shape a))) else Decline OutOfFuel.
Proof.
  destruct f as [|[|n]];[reflexivity|apply starved|apply sorted].
Qed.

End Transport.

Print Assumptions base.
Print Assumptions tag_infer.
Print Assumptions tag_core.
Print Assumptions tag_head.
Print Assumptions sorted.
Print Assumptions starved.
Print Assumptions supported.
Print Assumptions header.
