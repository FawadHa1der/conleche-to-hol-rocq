(** Exact lazy delta branches, head hints and asymmetric unfolding order. *)
From Stdlib Require Import Bool.Bool.
From ConLeche Require Import Syntax SourceIndex CoreDefEq CachedState CachedCoreCalls CachedGuards CachedDeltaBranches CachedDeltaStep
 CachedPointwise CachedViewReads CachedViewQuick CachedViewEqualityBasics.
Unset Implicit Arguments.
Module CachedViewDelta.
Import CachedState CachedPointwise CoreDefEq.
Section Reads.
Variables(p q:CachedCoreCalls.CoreFnsI)(a b:SourceIndex.Indexed).
Hypothesis Calls:CachedPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem quick mode d x y:Same(CachedDeltaBranches.quickI mode p d x y)(CachedDeltaBranches.quickI mode q d x y).
Proof. unfold CachedDeltaBranches.quickI;apply bind_same;[apply CachedViewQuick.quick;exact Calls|intro;apply reflexive]. Qed.
Theorem left mode d x y:Same(CachedDeltaBranches.leftI mode p a d x y)(CachedDeltaBranches.leftI mode q b d x y).
Proof.
 unfold CachedDeltaBranches.leftI;apply bind_same;[apply CachedViewReads.unfold_definition;exact Read|intros[x2|]];[|apply reflexive].
 apply bind_same;[exact(core p q Calls true d x2)|intro;apply quick].
Qed.
Theorem right mode d x y:Same(CachedDeltaBranches.rightI mode p a d x y)(CachedDeltaBranches.rightI mode q b d x y).
Proof.
 unfold CachedDeltaBranches.rightI;apply bind_same;[apply CachedViewReads.unfold_definition;exact Read|intros[y2|]];[|apply reflexive].
 apply bind_same;[exact(core p q Calls true d y2)|intro;apply quick].
Qed.
Theorem both mode d x y:Same(CachedDeltaBranches.bothI mode p a d x y)(CachedDeltaBranches.bothI mode q b d x y).
Proof.
 unfold CachedDeltaBranches.bothI;apply bind_same;[apply CachedViewReads.unfold_definition;exact Read|intro ox].
 apply bind_same;[apply CachedViewReads.unfold_definition;exact Read|intro oy];destruct ox as[x2|],oy as[y2|];try apply reflexive.
 apply bind_same;[exact(core p q Calls true d x2)|intro x3].
 apply bind_same;[exact(core p q Calls true d y2)|intro y3;apply quick].
Qed.
Theorem step mode d x y:Same(CachedDeltaStep.stepI mode p a d x y)(CachedDeltaStep.stepI mode q b d x y).
Proof.
 destruct(CachedViewReads.heads a b Read x)as[Hx[HintX[UnfoldX EtaX]]],(CachedViewReads.heads a b Read y)as[Hy[HintY[UnfoldY EtaY]]].
 unfold CachedDeltaStep.stepI;rewrite UnfoldX,UnfoldY,HintX,HintY.
 destruct(CachedGuards.unfoldableHeadC b x), (CachedGuards.unfoldableHeadC b y).
 - destruct(hintLt(CachedGuards.headHintC b y)(CachedGuards.headHintC b x));[apply left|].
   destruct(hintLt(CachedGuards.headHintC b x)(CachedGuards.headHintC b y));[apply right|].
   apply bind_same.
   + match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;
     [apply CachedViewEqualityBasics.spine;exact Calls|apply reflexive].
   + intros[];[apply reflexive|apply both].
 - apply bind_same;[apply CachedViewEqualityBasics.unfold_projection;exact Calls|intros[y2|]];[apply quick|apply left].
 - apply bind_same;[apply CachedViewEqualityBasics.unfold_projection;exact Calls|intros[x2|]];[apply quick|apply right].
 - apply reflexive.
Qed.
End Reads.
End CachedViewDelta.
Print Assumptions CachedViewDelta.step.
