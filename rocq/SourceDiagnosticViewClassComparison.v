(** Exact ordered recursor-class parameter and normalized-major checks. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDiagnosticState SourceIndex SourceDiagnosticRecTargets SourceDiagnosticPointwise SourceDiagnosticViewBlockOps.
Unset Implicit Arguments.
Module SourceDiagnosticViewClassComparison.
Import SourceDiagnosticRecTargets SourceDiagnosticPointwise.
Theorem map A B(f g:A->SourceDiagnosticState.CheckCM B):(forall x,Same(f x)(g x))->forall xs,Same(resultMapM f xs)(resultMapM g xs).
Proof.
 intros Next xs;induction xs;[apply reflexive|].
 cbn[resultMapM];apply bind_same;[apply Next|intro];apply bind_same;[exact IHxs|intro;apply reflexive].
Qed.
Section Ops.
Variables(p q:SourceDiagnosticBlockOps.SourceDiagnosticBlockOps.Ops)(a b:SourceIndex.Indexed).
Hypothesis Ops:SourceDiagnosticViewBlockOps.Equal p q.
Theorem parameters d absM pfvs xs:forall ys,
 Same(targetParamsDefEq p a d absM pfvs xs ys)(targetParamsDefEq q b d absM pfvs xs ys).
Proof.
 induction xs as[|x xs IH];intros[|y ys];try apply reflexive.
 cbn[targetParamsDefEq].
 repeat match goal with|-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;try apply reflexive;try apply IH.
 do 2(apply bind_same;[apply(SourceDiagnosticViewBlockOps.infer p q Ops)|intro]).
 apply bind_same;[apply(SourceDiagnosticViewBlockOps.equal p q Ops)|intros[];[apply IH|apply reflexive]].
Qed.
Theorem class shape formerTys pfvs us ds lvls eds:
 Same(targetClassMatch p a shape formerTys pfvs us ds lvls eds)(targetClassMatch q b shape formerTys pfvs us ds lvls eds).
Proof.
 unfold targetClassMatch;destruct(LevelCompare.UniverseCompare.isEquivList us lvls)as[[]|];try apply reflexive;apply parameters.
Qed.
Theorem normals shape formerTys pfvs us ds ctors es:
 Same(targetMajorNfs p a shape formerTys pfvs us ds ctors es)(targetMajorNfs q b shape formerTys pfvs us ds ctors es).
Proof.
 induction es;[apply reflexive|].
 cbn[targetMajorNfs];apply bind_same;[exact IHes|intro].
 destruct(List.existsb _ ctors);[apply bind_same;[apply class|intro;apply reflexive]|apply reflexive].
Qed.
Theorem types d xs:Same(targetPinTys p a d xs)(targetPinTys q b d xs).
Proof.
 induction xs;[apply reflexive|].
 cbn[targetPinTys];apply bind_same;[apply(SourceDiagnosticViewBlockOps.infer p q Ops)|intro;exact IHxs].
Qed.
Theorem pins rp m:Same(targetMajorPins p a rp m)(targetMajorPins q b rp m).
Proof.
 unfold targetMajorPins;destruct(BlockRecursor.BlockRecursors.majorMember m);[apply reflexive|].
 apply bind_same;[apply types|intro];apply bind_same;[apply(SourceDiagnosticViewBlockOps.infer p q Ops)|intro;apply reflexive].
Qed.
End Ops.
End SourceDiagnosticViewClassComparison.
Print Assumptions SourceDiagnosticViewClassComparison.normals.
Print Assumptions SourceDiagnosticViewClassComparison.pins.
