(** The target need not itself have an injectivity certificate. A
    pullback to such a theory is sufficient on the common-bottom image.
    Scoping follows from the original judgment before translation. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal LabelledProgram BottomWorld Pullback.
From Joint Require BottomProgram DLeafSimple DLeafDecide.
From Canopy Require Fixed Open.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition below F := exists E,VEnvWF E /\ DefEqInjectivity E /\ Pull F E.
Section Lower.
Context {F:VEnv} (wf:VEnvWF F) (low:below F) (U:nat).

Theorem exact G t T : VHasType F U (telescope G) (labelled B t) (A T) <->
  Arrows.typed (DLeafSimple.compatible bit) G t T.
Proof.
  split;[|exact (@BottomProgram.sound F wf U G t T)].
  intro ty. pose proof (@Fixed.scope F U G t wf (ex_intro _ _ ty)) as st.
  destruct low as (E&wfE&inj&pull).
  destruct (pull _ _ _ _ _ (valid wf U G) ty) as (f&K&cm&wk&h).
  rewrite (Fixed.context cm) in wk,h.
  rewrite !(Fixed.program cm),(Fixed.tree_fixed cm) in h.
  exact (proj1 (@Open.exact_type E wfE inj U K (Fixed.tail wk) G t T st) h).
Qed.

Theorem accepted G t T :
  VHasType F U (telescope G) (labelled B t) (A T) <->
  DLeafDecide.synth bit G t=Some (DLeafSimple.classify bit T).
Proof.
  rewrite exact. split;[apply DLeafDecide.computes|].
  intro eq. destruct (@DLeafDecide.witness bit G t _ eq) as (X&ty&same).
  eapply changeT;[exact ty|exact same].
Qed.

Theorem inhabits G t : VExprWF F U (telescope G) (labelled B t) <->
  DLeafDecide.synth bit G t<>None.
Proof.
  split.
  - intro known. pose proof (Fixed.scope wf known) as st.
    destruct known as [T ty]. destruct low as (E&wfE&inj&pull).
    destruct (pull _ _ _ _ _ (valid wf U G) ty) as (f&K&cm&wk&h).
    rewrite (Fixed.context cm) in wk,h. rewrite !(Fixed.program cm) in h.
    exact (proj2 (@Open.inhabits E wfE inj U K (Fixed.tail wk) G t st) (ex_intro _ _ h)).
  - destruct (DLeafDecide.synth bit G t) as [X|] eqn:out;[|contradiction].
    intros _. destruct (@DLeafDecide.witness bit G t X out) as [T [ok _]].
    exact (ex_intro _ _ (@BottomProgram.sound F wf U G t T ok)).
Qed.

Theorem decision G t u :
  VIsDefEqU F U (telescope G) (labelled B t) (labelled B u) <->
  DLeafDecide.compare bit G t u=true.
Proof.
  split.
  - intros [T ty].
    pose proof (@Fixed.scope F U G t wf (ex_intro _ _ (VIsDefEq_refl_l ty))) as st.
    pose proof (@Fixed.scope F U G u wf (ex_intro _ _ (VIsDefEq_refl_r ty))) as su.
    destruct low as (E&wfE&inj&pull).
    destruct (pull _ _ _ _ _ (valid wf U G) ty) as (f&K&cm&wk&h).
    rewrite (Fixed.context cm) in wk,h. rewrite !(Fixed.program cm) in h.
    exact (proj2 (@Open.decision E wfE inj U K (Fixed.tail wk) G t u st su) (ex_intro _ _ h)).
  - unfold DLeafDecide.compare.
    destruct (DLeafDecide.synth bit G t) as [X|] eqn:l;[|discriminate].
    destruct (DLeafDecide.synth bit G u) as [Y|] eqn:r;[|discriminate].
    destruct (DLeafDecide.eq_formula X Y) as [<-|];[|discriminate].
    intros _. destruct (@DLeafDecide.witness bit G t _ l) as [T [_ <-]].
    exists (A T). exact (VDF_proofIrrel (formed wf U _ T)
      (proj2 (accepted G t T) l) (proj2 (accepted G u T) r)).
Qed.
End Lower.

Print Assumptions exact.
Print Assumptions accepted.
Print Assumptions inhabits.
Print Assumptions decision.
