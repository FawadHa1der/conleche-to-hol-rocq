(** Exact lazy delta branches, head hints and asymmetric unfolding order. *)
From Stdlib Require Import Bool.Bool.
From ConLeche Require Import Syntax SourceIndex CoreDefEq SourceDiagnosticState SourceDiagnosticCore CachedGuards SourceDiagnosticDelta SourceDiagnosticDelta
 SourceDiagnosticPointwise CachedViewReads SourceDiagnosticViewReads SourceDiagnosticViewQuick SourceDiagnosticViewEqualityBasics.
Unset Implicit Arguments.
Module SourceDiagnosticViewDelta.
Import SourceDiagnosticState SourceDiagnosticPointwise CoreDefEq.
Section Reads.
Variables(p q:SourceDiagnosticCore.CoreFns)(a b:SourceIndex.Indexed).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem quick mode d x y:Same(SourceDiagnosticDelta.quickI mode p d x y)(SourceDiagnosticDelta.quickI mode q d x y).
Proof. unfold SourceDiagnosticDelta.quickI;apply bind_same;[apply SourceDiagnosticViewQuick.quick;exact Calls|intro;apply reflexive]. Qed.
Theorem left mode d x y:Same(SourceDiagnosticDelta.leftI mode p a d x y)(SourceDiagnosticDelta.leftI mode q b d x y).
Proof.
 unfold SourceDiagnosticDelta.leftI;apply bind_same;[apply SourceDiagnosticViewReads.unfold_definition;exact Read|intros[x2|]];[|apply reflexive].
 apply bind_same;[exact(core p q Calls true d x2)|intro;apply quick].
Qed.
Theorem right mode d x y:Same(SourceDiagnosticDelta.rightI mode p a d x y)(SourceDiagnosticDelta.rightI mode q b d x y).
Proof.
 unfold SourceDiagnosticDelta.rightI;apply bind_same;[apply SourceDiagnosticViewReads.unfold_definition;exact Read|intros[y2|]];[|apply reflexive].
 apply bind_same;[exact(core p q Calls true d y2)|intro;apply quick].
Qed.
Theorem both mode d x y:Same(SourceDiagnosticDelta.bothI mode p a d x y)(SourceDiagnosticDelta.bothI mode q b d x y).
Proof.
 unfold SourceDiagnosticDelta.bothI;apply bind_same;[apply SourceDiagnosticViewReads.unfold_definition;exact Read|intro ox].
 apply bind_same;[apply SourceDiagnosticViewReads.unfold_definition;exact Read|intro oy];destruct ox as[x2|],oy as[y2|];try apply reflexive.
 apply bind_same;[exact(core p q Calls true d x2)|intro x3].
 apply bind_same;[exact(core p q Calls true d y2)|intro y3;apply quick].
Qed.
Theorem step mode d x y:Same(SourceDiagnosticDelta.stepI mode p a d x y)(SourceDiagnosticDelta.stepI mode q b d x y).
Proof.
 destruct(CachedViewReads.heads a b Read x)as[Hx[HintX[UnfoldX EtaX]]],(CachedViewReads.heads a b Read y)as[Hy[HintY[UnfoldY EtaY]]].
 unfold SourceDiagnosticDelta.stepI;rewrite UnfoldX,UnfoldY,HintX,HintY.
 destruct(CachedGuards.unfoldableHeadC b x), (CachedGuards.unfoldableHeadC b y).
 - destruct(hintLt(CachedGuards.headHintC b y)(CachedGuards.headHintC b x));[apply left|].
   destruct(hintLt(CachedGuards.headHintC b x)(CachedGuards.headHintC b y));[apply right|].
   apply bind_same.
   + match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;
     [apply SourceDiagnosticViewEqualityBasics.spine;exact Calls|apply reflexive].
   + intros[];[apply reflexive|apply both].
 - apply bind_same;[apply SourceDiagnosticViewEqualityBasics.unfold_projection;exact Calls|intros[y2|]];[apply quick|apply left].
 - apply bind_same;[apply SourceDiagnosticViewEqualityBasics.unfold_projection;exact Calls|intros[x2|]];[apply quick|apply right].
 - apply reflexive.
Qed.
End Reads.
End SourceDiagnosticViewDelta.
Print Assumptions SourceDiagnosticViewDelta.step.
