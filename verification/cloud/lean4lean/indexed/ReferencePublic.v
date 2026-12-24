(** An arbitrary arrow signature in a certified checker. The body
    need not be an identity, or even available for unfolding. *)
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
From LeanPort Require Import Primitives.

From Joint Require Import BottomView AtomCost BottomCost.
From Joint Require ReferenceHistory.

Definition call n t := EApp (ReferenceInfer.ref n) (body t).
Definition sample_at a b G t := BottomCost.supplied a b (analyze G t).

Section Signature.
Variables (env:environment) (n:name) (s:style) (a b:Arrows.tree) (value:expr).
Hypothesis hit : find_decl n env=Some (entry s n [] (paint (arr a b)) value).

Lemma infer_result G t f :
  infer f env [] (ctx G) (call n t) =
  let y:=sample_at a b G t in
  if S (fst y)<=?f then outcome (snd y) else Decline OutOfFuel.
Proof. exact (@ReferenceInfer.application env n s (arr a b) value G t f hit). Qed.

Theorem check_result G t c f :
  check f env [] (ctx G) (call n t) (paint c) =
  let y:=sample_at a b G t in
  if BottomCheck.price y c <=? f then BottomCheck.decision y c else Decline OutOfFuel.
Proof.
  unfold check. rewrite BottomCheck.sort,infer_result. cbv zeta.
  destruct (sample_at a b G t) as [k [x|e]];unfold BottomCheck.price,BottomCheck.decision;cbn [fst snd].
  - destruct (Nat.leb_spec 2 f),(Nat.leb_spec (S k) f),
      (Nat.leb_spec (Nat.max (S k) (Nat.max 2 (BottomCompare.bill x c))) f);
      try lia;try reflexivity;cbn [outcome Syntax.bind];rewrite BottomCheck.conversion;
      destruct (Nat.leb_spec (BottomCompare.bill x c) f);try lia;reflexivity.
  - destruct (Nat.leb_spec 2 f),(Nat.leb_spec (S k) f),
      (Nat.leb_spec (Nat.max (S k) (Nat.max 2 0)) f);try lia;reflexivity.
Qed.

Lemma accepted G t :
  (exists X, outcome (snd (sample_at a b G t))=Accept X) <-> matches G t a.
Proof.
  unfold matches,sample_at. rewrite <-BottomCost.source.
  destruct (analyze G t) as [k [x|e]];cbn [supplied meaning fst snd].
  - destruct (BottomCompare.same a x) eqn:test.
    + apply BottomCompare.agrees in test. rewrite test. split;[auto|intros;eexists;reflexivity].
    + split;[intros [X bad];discriminate|]. intro eq. injection eq as eq.
      symmetry in eq. apply BottomCompare.agrees in eq. congruence.
  - split;[intros [X bad];discriminate|discriminate].
Qed.

Lemma checked G t c :
  BottomCheck.decision (sample_at a b G t) c=Accept tt <->
  matches G t a /\ BottomCompare.same b c=true.
Proof.
  rewrite <-accepted. unfold sample_at.
  destruct (analyze G t) as [k [x|e]];cbn [supplied fst snd].
  - destruct (BottomCompare.same a x).
    + unfold BottomCheck.decision,require. cbn [snd]. destruct (BottomCompare.same b c);
        split;try discriminate;try tauto;[intro;split;[eexists;reflexivity|reflexivity]|intros [_ bad];discriminate].
    + split;[discriminate|intros [[x' bad] _];discriminate].
  - split;[discriminate|intros [[x' bad] _];discriminate].
Qed.

Variables (tr:list VDecl) (E:VEnv).
Hypothesis state : certified env tr E.
Let wf := VEnvDeclsWF_to_VEnvWF (history state).
Let inj := safe state.

Lemma operator G : VHasType E 0 (telescope G) (VConst n []) (A (arr a b)).
Proof.
  assert (one : infer 1 env [] empty_context (EConst n [])=Accept (paint (arr a b))).
  { exact (@ReferenceInfer.lookup env n s _ value 0 empty_context true hit). }
  destruct (PrefixMatchInst.infer_constant (proj1 (proj2 (recover state))) one)
    as (x & T & rx & rt & typed).
  rewrite BottomAdmit.read_header in rt. cbn [CallReader.read] in rx.
  injection rt as <-. injection rx as <-. exact (typed (telescope G)).
Qed.

Theorem inference G t f :
  (exists X, infer f env [] (ctx G) (call n t)=Accept X) <->
  S (fst (sample_at a b G t))<=f /\ VExprWF E 0 (telescope G) (invoke n t).
Proof.
  rewrite (@inhabits E wf inj 0 G n a b (operator G) t),<-accepted.
  setoid_rewrite infer_result. cbv zeta. destruct (Nat.leb_spec (S (fst (sample_at a b G t))) f).
  - tauto.
  - split;[intros [X bad];discriminate|intros [bad _];lia].
Qed.

Theorem checking G t c f :
  check f env [] (ctx G) (call n t) (paint c)=Accept tt <->
  BottomCheck.price (sample_at a b G t) c<=f /\
  VHasType E 0 (telescope G) (invoke n t) (A c).
Proof.
  rewrite check_result,(@principal E wf inj 0 G n a b (operator G) t (A c)).
  rewrite (@rigid E wf inj 0 _ b c (valid wf 0 G)). unfold DLeafSimple.compatible.
  rewrite <-BottomCompare.agrees,<-checked. cbv zeta.
  destruct (Nat.leb_spec (BottomCheck.price (sample_at a b G t) c) f).
  - tauto.
  - split;[discriminate|intros [bad _];lia].
Qed.

End Signature.

Print Assumptions inference.
Print Assumptions checking.

Print Assumptions infer_result.
Print Assumptions check_result.
Print Assumptions accepted.
Print Assumptions checked.
Print Assumptions operator.
