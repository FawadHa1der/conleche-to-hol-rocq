(** Concrete leaf heads and argument splitting for fieldCall_core.
    Key parameters read below the constructor/call extension, while the
    retained indices read exactly as the generated recursive call. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity
  OpenTyping FlatPosMono HoleMono CtorReturn CallSubstitutionSyntax CallSubstitutionReading CallWalkSemantics.
Import ListNotations.
Unset Implicit Arguments.
Module CallArgumentReadings.
Import BlockPositivity OpenTyping FlatPositivityMono CallSubstitutionSyntax.
Section Arguments.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem head_fvar:forall dep extra sigma v ty,v<dep->
  interp cval env phi(HoleMonotonicity.consList extra sigma)(readAt(dep+length extra)(EFVar v ty))=sigma(dep-1-v).
Proof.
  intros dep extra sigma v ty bound;cbn[readAt closeN interp].
  rewrite ConstructorReturnReading.consList_high by lia;f_equal;lia.
Qed.
Theorem split:forall args n dep extra sigma indices,n<=length args->
  Forall(Scoped dep)(firstn n args)->length indices=length args-n->
  (forall j e,nth_error args(n+j)=Some e->nth_error indices j=
    Some(interp cval env phi(HoleMonotonicity.consList extra sigma)(readAt(dep+length extra)e)))->
  map(fun e=>interp cval env phi(HoleMonotonicity.consList extra sigma)(readAt(dep+length extra)e))args=
    map(fun e=>interp cval env phi sigma(readAt dep e))(firstn n args)++indices.
Proof.
  intros args n dep extra sigma indices bound prefix count tail.
  rewrite <-(firstn_skipn n args)at 1;rewrite map_app;f_equal.
  - apply map_ext_in;intros e member;apply CallSubstitutionReading.old_read.
    exact(proj1(Forall_forall _ _)prefix e member).
  - apply nth_error_ext;intro j;rewrite nth_error_map,nth_error_skipn.
    destruct(nth_error args(n+j))as[e|]eqn:found.
    + cbn[option_map];symmetry;exact(tail j e found).
    + cbn[option_map];symmetry;apply nth_error_None;apply nth_error_None in found;lia.
Qed.
Theorem indices:forall b D s,(forall i,i<b->Scoped D(s i))->forall names lo hi rule walk,
  HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles b lo hi)
    (CallSubstitutionReading.frame cval env phi b D s rule)walk->forall ys args generated,
  Forall(Scoped(b+length ys))args->Forall(fun e=>nestOcc names lo hi e=false)args->
  Forall2(fun a w=>ErasedEq w(substFvars b D s a))args generated->
  map(fun w=>interp cval env phi(HoleMonotonicity.consList ys rule)(readAt(D+length ys)w))generated=
  map(fun a=>interp cval env phi(HoleMonotonicity.consList ys walk)(readAt(b+length ys)a))args.
Proof.
  intros b D s safe names lo hi rule walk agree ys args generated scoped free related.
  revert scoped free;induction related as[|x y args generated equal related IH];intros scoped free;[reflexivity|].
  pose proof(Forall_inv scoped)as head_scope;pose proof(Forall_inv free)as head_free.
  pose proof(Forall_inv_tail scoped)as tail_scope;pose proof(Forall_inv_tail free)as tail_free.
  cbn[map];f_equal.
  - exact(CallWalkSemantics.index C M H cval env phi b D s safe lo hi names rule walk agree ys x y head_scope head_free equal).
  - apply IH;assumption.
Qed.
End Arguments.
End CallArgumentReadings.
Print Assumptions CallArgumentReadings.split.
Print Assumptions CallArgumentReadings.indices.
