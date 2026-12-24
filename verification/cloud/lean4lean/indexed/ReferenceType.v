(** A real global operator in a bottom program. Its definition can
    be hidden. The only semantic requirement on the operator itself
    is a typing at the indicated arrow. The argument is arbitrary. *)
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

Definition invoke n t := VApp (VConst n []) (labelled B t).
Definition matches G t a :=
  DLeafDecide.synth bit G t=Some (DLeafSimple.classify bit a).

Section One.
Context {E:VEnv} (wf:VEnvWF E) (inj:DefEqInjectivity E).
Variable U:nat.
Variable G:list Arrows.tree.
Variable n:name.
Variables a b:Arrows.tree.
Let ctx := valid wf U G.
Hypothesis op : VHasType E U (telescope G) (VConst n []) (A (arr a b)).

Theorem apply_arg t : matches G t a -> VHasType E U (telescope G) (invoke n t) (A b).
Proof.
  intro h. apply (@BottomProgram.accepted E wf inj U G t a) in h.
  pose proof op as fn. rewrite fork in fn. pose proof (VHasType_app fn h) as app.
  now rewrite fixed in app.
Qed.

Theorem necessary t : VExprWF E U (telescope G) (invoke n t) -> matches G t a.
Proof.
  intros [T ty]. unfold invoke in ty.
  destruct (VHasType_app_inv wf ctx ty) as [D [R [fn arg]]].
  pose proof (VIsDefEq_uniqU wf inj ctx op fn) as pi. rewrite fork in pi.
  destruct (proj1 (VIsDefEqU_forallE_inv wf inj ctx pi)) as [u dom].
  exact (proj2 (@BottomProgram.accepted E wf inj U G t a) (VDF_defeqDF (VDF_symm dom) arg)).
Qed.

Theorem principal t Y :
  VHasType E U (telescope G) (invoke n t) Y <->
  matches G t a /\ VIsDefEqU E U (telescope G) (A b) Y.
Proof.
  split.
  - intro typed. pose proof (@necessary t (ex_intro _ _ typed)) as ok.
    exact (conj ok (VIsDefEq_uniqU wf inj ctx (apply_arg ok) typed)).
  - intros [ok eq].
    exact (VDF_defeqDF (VIsDefEqU_of_l wf inj ctx eq (formed wf U _ b)) (apply_arg ok)).
Qed.

Theorem inhabits t : VExprWF E U (telescope G) (invoke n t) <-> matches G t a.
Proof. split;[apply necessary|intro ok;exact (ex_intro _ _ (apply_arg ok))]. Qed.

End One.

Lemma identity G a b :
  matches G (BottomSelf.ident b) a <-> BottomCompare.same a (arr b b)=true.
Proof.
  rewrite BottomCompare.agrees. unfold matches. cbn [BottomSelf.ident DLeafDecide.synth nth_error option_map DLeafSimple.classify].
  split;congruence.
Qed.

Print Assumptions apply_arg.
Print Assumptions necessary.
Print Assumptions principal.
Print Assumptions inhabits.
Print Assumptions identity.
