(** The actual generated call target applies the selected constructor
    field to precisely its IH telescope arguments. This removes the
    default-expression reading from the generated graph's major value. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel UnionRec
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc
  CtorReturn FieldInvariants BlockParameterValues GeneratedIHReading GeneratedCallData GeneratedCallRun.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedCallTarget.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono.
Section Values.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(base:nat->V).
Theorem applied:forall rp nf declared fvs rest g t tele w vs indices,
  openPisAtFvars nf declared rp=Some(fvs,rest)->
  ihParts g t tele w(rp+nf)=Some(vs,indices)->forall xs fs args i,
  length xs=rp->length fs=nf->i<nf->
  HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(xs++fs)base)
    (FlatTelescopeAccessibility.readFields(rp+nf)(map fvarTypeD vs))args->
  interp cval env phi(HoleMonotonicity.consList args(HoleMonotonicity.consList(xs++fs)base))
    (readAt(rp+nf+length vs)(mkAppN(nth i fvs defaultExpr)vs))=SpineModel.apps(nth i fs(P.pt C M))args.
Proof.
  intros rp nf declared fvs rest g t tele w vs indices opened parts xs fs args i prefix fields bound fitted.
  unfold ihParts in parts;destruct(openPisAtFvars tele w(rp+nf))as[[vs' leaf]|]eqn:openedIH;try discriminate.
  inversion parts;subst vs' indices.
  destruct(openPisAtFvars_vars nf declared rp fvs rest opened)as[fvcount vars].
  destruct(vars i(nth i fvs defaultExpr)ltac:(apply nth_error_nth';lia))as[ty image].
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ fitted)as size.
  rewrite ConstructorFieldInvariants.readFields_length,length_map in size.
  destruct(openPisAtFvars_vars tele w(rp+nf)vs leaf openedIH)as[vcount more].
  unfold readAt;rewrite closeN_mkAppN,SpineModel.interp_apps,map_map,image.
  pose proof(GeneratedIHReading.openers_read C M H cval env phi tele w(rp+nf)vs leaf openedIH args
    (HoleMonotonicity.consList(xs++fs)base)ltac:(lia))as inputs.
  unfold readAt in inputs;unfold ST in *;rewrite vcount in *;rewrite inputs.
  replace(rp+nf+tele)with(rp+nf+length args)by lia.
  pose proof(GeneratedIHReading.old_read C M H cval env phi(EFVar(rp+i)ty)(rp+nf)
    ltac:(split;cbn;lia)args(HoleMonotonicity.consList(xs++fs)base))as unchanged.
  unfold readAt,ST in unchanged;rewrite unchanged;cbn[closeN interp].
  replace(0+(rp+nf-1-(rp+i)))with(length(xs++fs)-1-(rp+i))by(rewrite length_app;lia).
  rewrite(BlockParameterValues.consList_nth V(xs++fs)base(P.pt C M)(rp+i)ltac:(rewrite length_app;lia)).
  rewrite app_nth2 by lia;rewrite prefix;replace(rp+i-rp)with i by lia;reflexivity.
Qed.
Theorem target:forall g rd x fvs rest ws i t tele vs indices,
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))=Some(fvs,rest)->
  ihParts g t tele(nth i ws defaultExpr)(length(genPrefix g)+ctorNumFields x)=Some(vs,indices)->
  forall tup xs fs args,length xs=length(genPrefix g)->length fs=ctorNumFields x->i<ctorNumFields x->
  HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(xs++fs)base)
    (FlatTelescopeAccessibility.readFields(length(genPrefix g)+ctorNumFields x)(map fvarTypeD vs))args->
  GeneratedCallData.targetValue C M H cval env phi tup base(GeneratedCallData.row g rd x fvs ws(i,(t,tele)))xs fs args=
    UnionRecursion.tagged C M(GeneratedCallData.recursor rd t)
      (tup(GeneratedCallData.recursor rd t)(map(fun e=>interp cval env phi(HoleMonotonicity.consList args(HoleMonotonicity.consList(xs++fs)base))
        (readAt(length(genPrefix g)+ctorNumFields x+length vs)e))indices))
      (SpineModel.apps(nth i fs(P.pt C M))args).
Proof.
  intros g rd x fvs rest ws i t tele vs indices opened parts tup xs fs args prefix fields bound fitted.
  rewrite(GeneratedCallRun.row_read _ _ _ _ _ _ _ _ _ _ parts).
  unfold GeneratedCallData.targetValue,GeneratedCallData.valuation;cbn[GeneratedCallData.callee GeneratedCallData.indices GeneratedCallData.applied].
  pose proof(applied _ _ _ _ _ _ _ _ _ _ _ opened parts xs fs args i prefix fields bound fitted)as value.
  unfold ST in *;rewrite map_map,value;reflexivity.
Qed.
End Values.
End GeneratedCallTarget.
Print Assumptions GeneratedCallTarget.target.
