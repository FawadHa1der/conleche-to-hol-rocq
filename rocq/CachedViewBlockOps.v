(** Pointwise equality of the actual shared block-operation instances.
    Their explicit environment arguments are ignored by construction;
    cached calls still use the respective fixed views. *)
From ConLeche Require Import Syntax SourceIndex CachedBlockOps CachedPointwise CachedViewBinders CachedViewKnot.
Unset Implicit Arguments.
Module CachedViewBlockOps.
Import CachedBlockOps CachedPointwise.
Record Equal(p q:Ops):Prop:=mkEqual{
 infer:forall a b d e,Same(opInfer p a d e)(opInfer q b d e);
 equal:forall a b d x y,Same(opDefEq p a d x y)(opDefEq q b d x y);
 sort:forall a b d e,Same(opEnsureSort p a d e)(opEnsureSort q b d e);
 normal:forall a b d e,Same(opWhnf p a d e)(opWhnf q b d e)}.
Theorem shared mode fuel a b:(forall n,SourceIndex.find a n=SourceIndex.find b n)->
 (forall n,SourceIndex.findTable a n=SourceIndex.findTable b n)->
 Equal(CachedBlockOps.shared mode fuel a)(CachedBlockOps.shared mode fuel b).
Proof.
 intros Read Table;pose proof(CachedViewKnot.knot a b Read Table fuel mode)as Calls.
 constructor;intros;cbn[CachedBlockOps.shared opInfer opDefEq opEnsureSort opWhnf].
 - apply(CachedPointwise.infer _ _ Calls).
 - apply(CachedPointwise.equal _ _ Calls).
 - apply CachedViewBinders.sort;exact Calls.
 - apply(CachedPointwise.normal _ _ Calls).
Qed.
Theorem rule mode fuel a b:(forall n,SourceIndex.find a n=SourceIndex.find b n)->
 (forall n,SourceIndex.findTable a n=SourceIndex.findTable b n)->
 Equal(CachedBlockOps.rule mode fuel a)(CachedBlockOps.rule mode fuel b).
Proof.
 intros Read Table;pose proof(shared mode fuel a b Read Table)as Ops.
 constructor;intros;cbn[CachedBlockOps.rule opInfer opDefEq opEnsureSort opWhnf].
 - apply bind_same;[apply reflexive|intro].
   apply bind_same;[apply(infer _ _ Ops)|intro;apply reflexive].
 - apply(equal _ _ Ops).
 - apply(sort _ _ Ops).
 - apply(normal _ _ Ops).
Qed.
End CachedViewBlockOps.
Print Assumptions CachedViewBlockOps.shared.
Print Assumptions CachedViewBlockOps.rule.
