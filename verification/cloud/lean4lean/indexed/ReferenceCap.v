(** The round bound is visible even on a body that is accepted as
    an actual new definition and has a declarative certificate. *)
(** A complete synthesis test at the original bottom interpretation.
    Bottom itself is a product, but its domain is a sort. A translated
    argument can only have a type convertible to a product. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomWorld.

From Joint Require BottomProgram BottomAdmit BottomCompare BottomSelf BottomView.
From Joint Require Import PrefixMatchReplay PrefixMatchRead PrefixMatch PrefixMatchBridge
  PrefixMatchStream PrefixMatchAlias MotiveDeclHistory.
From Joint Require PrefixMatchInst BottomBatch BottomRun AfterBatch.

From Joint Require Import ReferenceType.
From Joint Require ReferenceInfer BottomCost BottomCheck BottomPublic AtomCost.
From LeanPort Require Import Primitives Declarations.

From Joint Require Import BottomView AtomCost BottomCost.
From Joint Require ReferenceHistory.

From Joint Require Import ReferencePublic BottomAdmit.
From Joint Require BottomEntry HorizonAdmit GateAdmit DLeafMachine AtomProof.

From Joint Require Import ReferenceAdmit.
From Joint Require LimitGate BottomHistory.

From LeanPort Require Import WhnfPolicy.
From Joint Require Import ReferenceWhnfChain.
From Joint Require ReferenceWhnf ReferenceWhnfTyped BottomSelfPublic BottomSelfBill BottomRun.

Section Capped.
Variables (env:environment) (n:name) (s:style) (b:tree).
Let a:=arr b b.
Hypothesis hit : ReferenceInfer.present env n s a.
Variables (m:name) (hint:reducibility_hints).
Hypothesis free : find_decl m env=None.
Hypothesis ordinary : name_mem m reserved_names=false.
Let f:=BottomSelfPublic.bind_fuel b.
Definition next d := entry (definition hint) m [] (paint a) (nest n b (S d))::env.

Lemma installed d :
  admit f env (submit (definition hint) m [] (paint a) (nest n b (S d)))=Accept (next d).
Proof.
  assert (enough : 2<=f).
  { unfold f,BottomSelfPublic.bind_fuel. pose proof (BottomSelfBill.positive (arr b b) (arr b b)). lia. }
  pose proof (@ReferenceWhnfTyped.checking env n s b hit [] d f) as ok.
  change (check f env [] empty_context (nest n b (S d)) (paint a)=
    if f<=?f then Accept tt else Decline OutOfFuel) in ok. rewrite Nat.leb_refl in ok.
  unfold submit,admit,checked_constant.
  rewrite BottomEntry.head,free,(proj2 (Nat.leb_le _ _) enough),
    (GateAdmit.scope_of_read (ReferenceWhnfTyped.projection n b 0 (S d))),ok.
  rewrite HorizonAdmit.ordinary by assumption. reflexivity.
Qed.

Theorem boundary d : certifiable env -> ReferenceWhnf.opens s=true ->
  normal_whnf_rounds<=S d ->
  let x:=nest n b (S d) in
  admit f env (submit (definition hint) m [] (paint a) x)=Accept (next d) /\
  certifiable (next d) /\
  infer f env [] empty_context x=Accept (paint a) /\
  check f env [] empty_context x (paint a)=Accept tt /\
  forall fuel, whnf fuel env [] empty_context x=Decline OutOfFuel.
Proof.
  intros (tr & E & state) op tall. cbv zeta. split;[apply installed|]. split.
  - apply (certify_body state free (read_header a) (ReferenceWhnfTyped.projection n b 0 (S d))).
    apply ReferenceWhnfTyped.typed_chain;[exact (VEnvDeclsWF_to_VEnvWF (history state))|].
    exact (@operator env n s a a (body (BottomSelf.ident a)) hit tr E state []).
  - exact (@ReferenceWhnfTyped.cutoff env n s b hit [] d op tall).
Qed.
End Capped.

Print Assumptions installed.
Print Assumptions boundary.
