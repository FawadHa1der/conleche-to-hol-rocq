(** Pointwise equality of the actual shared block-operation instances.
    Their explicit environment arguments are ignored by construction;
    cached calls still use the respective fixed views. *)
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticBlockOps SourceDiagnosticPointwise SourceDiagnosticViewBinders SourceDiagnosticViewKnot.
Unset Implicit Arguments.
Module SourceDiagnosticViewBlockOps.
Import SourceDiagnosticBlockOps SourceDiagnosticPointwise.
Record Equal(p q:Ops):Prop:=mkEqual{
 infer:forall a b d e,Same(opInfer p a d e)(opInfer q b d e);
 equal:forall a b d x y,Same(opDefEq p a d x y)(opDefEq q b d x y);
 sort:forall a b d e,Same(opEnsureSort p a d e)(opEnsureSort q b d e);
 normal:forall a b d e,Same(opWhnf p a d e)(opWhnf q b d e)}.
Theorem shared mode fuel a b:(forall n,SourceIndex.find a n=SourceIndex.find b n)->
 (forall n,SourceIndex.findTable a n=SourceIndex.findTable b n)->
 Equal(SourceDiagnosticBlockOps.shared mode fuel a)(SourceDiagnosticBlockOps.shared mode fuel b).
Proof.
 intros Read Table;pose proof(SourceDiagnosticViewKnot.knot a b Read Table fuel mode)as Calls.
 constructor;intros;cbn[SourceDiagnosticBlockOps.shared opInfer opDefEq opEnsureSort opWhnf].
 - apply(SourceDiagnosticPointwise.infer _ _ Calls).
 - apply(SourceDiagnosticPointwise.equal _ _ Calls).
 - apply SourceDiagnosticViewBinders.sort;exact Calls.
 - apply(SourceDiagnosticPointwise.normal _ _ Calls).
Qed.
Theorem rule mode fuel a b:(forall n,SourceIndex.find a n=SourceIndex.find b n)->
 (forall n,SourceIndex.findTable a n=SourceIndex.findTable b n)->
 Equal(SourceDiagnosticBlockOps.rule mode fuel a)(SourceDiagnosticBlockOps.rule mode fuel b).
Proof.
 intros Read Table;pose proof(shared mode fuel a b Read Table)as Ops.
 constructor;intros;cbn[SourceDiagnosticBlockOps.rule opInfer opDefEq opEnsureSort opWhnf].
 - apply bind_same;[apply reflexive|intro].
   apply bind_same;[apply(infer _ _ Ops)|intro;apply reflexive].
 - apply(equal _ _ Ops).
 - apply(sort _ _ Ops).
 - apply(normal _ _ Ops).
Qed.
End SourceDiagnosticViewBlockOps.
Print Assumptions SourceDiagnosticViewBlockOps.shared.
Print Assumptions SourceDiagnosticViewBlockOps.rule.
