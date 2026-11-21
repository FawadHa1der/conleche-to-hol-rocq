(** Exact recursive-field classification and normalized constructor
    selection for the actual generated recursor check. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockRecursor SourceIndex SourceDiagnosticRecTargets SourceDiagnosticRecConstructors
 SourceDiagnosticPointwise SourceDiagnosticViewBlockOps SourceDiagnosticViewClassComparison.
Unset Implicit Arguments.
Module SourceDiagnosticViewClassFields.
Import BlockRecursors SourceDiagnosticRecTargets SourceDiagnosticRecConstructors SourceDiagnosticPointwise.
Section Ops.
Variables(p q:SourceDiagnosticBlockOps.SourceDiagnosticBlockOps.Ops)(a b:SourceIndex.Indexed).
Hypothesis Ops:SourceDiagnosticViewBlockOps.Equal p q.
Theorem field shape formerTys mc tele majDom f:
 Same(targetK53 p a shape formerTys mc tele majDom f)(targetK53 q b shape formerTys mc tele majDom f).
Proof.
 unfold targetK53;destruct(InductiveBlocks.stripPis(length tele)f)as[[teleW leafW]|];[|apply reflexive].
 match goal with|-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;[apply reflexive|].
 destruct(getAppFn leafW);try apply reflexive;destruct(getAppFn majDom);try apply reflexive.
 match goal with|-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;[apply SourceDiagnosticViewClassComparison.class;exact Ops|apply reflexive].
Qed.
Theorem nodes shape formerTys mc tele leaf fvs i ctor es:
 Same(classNodesAgree p a shape formerTys mc tele leaf fvs i ctor es)(classNodesAgree q b shape formerTys mc tele leaf fvs i ctor es).
Proof.
 induction es;[apply reflexive|].
 cbn[classNodesAgree];apply bind_same;[apply reflexive|intro].
 apply bind_same;[apply field|intro];apply bind_same;[apply reflexive|intro;exact IHes].
Qed.
Theorem fields shape formerTys ms fvs ctor es ks:forall i,
 Same(classFieldsAgree p a shape formerTys ms fvs ctor es i ks)(classFieldsAgree q b shape formerTys ms fvs ctor es i ks).
Proof.
 induction ks as[|k ks IH];intro i;[apply reflexive|].
 destruct k;cbn[classFieldsAgree];[apply IH|].
 do 2(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply nodes|intro;apply IH].
Qed.
Theorem ctor shape formerTys rd ms c ca:
 Same(classCtorOf p a shape formerTys rd ms c ca)(classCtorOf q b shape formerTys rd ms c ca).
Proof.
 unfold classCtorOf;do 4(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply fields|intro;apply reflexive].
Qed.
Theorem ctors shape formerTys rd ms c cas:
 Same(classCtorsOf p a shape formerTys rd ms c cas)(classCtorsOf q b shape formerTys rd ms c cas).
Proof. unfold classCtorsOf;apply SourceDiagnosticViewClassComparison.map;intro;apply ctor. Qed.
Theorem classes shape formerTys rd ms targets:forall c,
 Same(classesCtors p a shape formerTys rd ms c targets)(classesCtors q b shape formerTys rd ms c targets).
Proof.
 induction targets;intro c;[apply reflexive|].
 cbn[classesCtors];apply bind_same;[apply ctors|intro];apply bind_same;[apply IHtargets|intro;apply reflexive].
Qed.
Theorem normals shape formerTys tbl ms:Same(classesNfs p a shape formerTys tbl ms)(classesNfs q b shape formerTys tbl ms).
Proof.
 induction ms;[apply reflexive|].
 cbn[classesNfs];apply bind_same;[apply SourceDiagnosticViewClassComparison.normals;exact Ops|intro].
 apply bind_same;[exact IHms|intro;apply reflexive].
Qed.
End Ops.
End SourceDiagnosticViewClassFields.
Print Assumptions SourceDiagnosticViewClassFields.classes.
Print Assumptions SourceDiagnosticViewClassFields.normals.
