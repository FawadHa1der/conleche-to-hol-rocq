(** A checked N2 guard gives progressive agreement of the original raw
    index domains after the actual parameter expressions are evaluated.
    Exact sort-telescope syntax supplies residual arity and binder bounds. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping SourceFrame FormerCheckFacts FlatPosMono HoleMono ParameterReading NestCrestFrames NestedIndexSyntax
  SpecializedTelescopeDomains TelescopeAgreement TelescopeN2 TelescopeInstantiationShape.
Import ListNotations.
Unset Implicit Arguments.
Module RawTelescopeN2.
Import BlockInstallation BlockPositivity OpenTyping.
Section Agreement.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem indices:forall ctx hi key ni ty e ps fs s d,
  nestInstType ctx hi key=ret(ni,ty)->e=InductiveBlocks.mkPis(ps++fs)(ESort s)->
  length(keyArgs key)=length ps->instPisWith(keyArgs key)e=Some ty->
  SourceFrame.Frame 0 e->Forall(SourceFrame.Frame d)(keyArgs key)->forall rho rho',
  HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles d(ctxNumParams ctx)hi)rho rho'->
  TelescopeAgreement.Equal C M H cval env phi
    (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho(readAt d a))(keyArgs key))rho)
    (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho'(readAt d a))(keyArgs key))rho')fs.
Proof.
  intros ctx hi key ni ty e ps fs s d run shape count instantiated closed arguments rho rho' agree.
  pose proof closed as[ew[eb el]];pose proof(SourceFrame.wscoped_range _ _ ew)as er.
  destruct(TelescopeInstantiationShape.specialized(keyArgs key)ps fs s ty count ltac:(rewrite <-shape;exact instantiated))
    as[gs[ty_shape gs_count]].
  destruct(NestedIndexSyntax.checked ctx hi key ni ty run)
    as[cv[caps[level[lookup[levels[params[inst[sort[arity rest]]]]]]]]].
  rewrite ty_shape,FormerCheckFacts.piBinders_mkPis_sort in arity;cbn[fst]in arity.
  assert(ty_frame:SourceFrame.Frame d ty).
  { apply(NestCrestFrames.instantiate(keyArgs key)e ty d arguments);[|exact instantiated].
    split;[exact(SourceFrame.wscoped_mono e 0 d ltac:(lia)ew)|auto]. }
  destruct ty_frame as[tw[tb tl]];pose proof(SourceFrame.wscoped_range _ _ tw)as tr.
  assert(param_strip:InductiveBlocks.stripPis(length(keyArgs key))e=Some(ps,InductiveBlocks.mkPis fs(ESort s))).
  { rewrite shape,count,TelescopeInstantiationShape.append;apply TelescopeInstantiationShape.prefix. }
  assert(field_strip:InductiveBlocks.stripPis ni(InductiveBlocks.mkPis fs(ESort s))=Some(fs,ESort s)).
  { rewrite arity,gs_count;apply TelescopeInstantiationShape.prefix. }
  assert(tail_strip:InductiveBlocks.stripPis ni ty=Some(gs,ESort s)).
  { rewrite ty_shape,arity;apply TelescopeInstantiationShape.prefix. }
  pose proof(TelescopeN2.specialized C M H cval env phi ctx hi key ni ty(keyArgs key)e ps
    (InductiveBlocks.mkPis fs(ESort s))fs(ESort s)gs s d eq_refl run
    ltac:(intros a ha;destruct(proj1(Forall_forall _ _)arguments a ha)as[aw[ab al]];split;[exact(SourceFrame.wscoped_range _ _ aw)|exact ab])
    ltac:(split;lia)param_strip field_strip instantiated tail_strip tr tb rho rho' agree)as equal.
  rewrite SpecializedTelescopeDomains.closeFields_no_free in equal;[exact equal|].
  destruct(ParameterTelescopeReading.stripPis_bounds _ _ _ _ param_strip 0 0 er ltac:(lia))as[br bb].
  apply(SpecializedTelescopeDomains.strip_scoped ni _ fs(ESort s)field_strip 0(length(keyArgs key)));lia.
Qed.
End Agreement.
End RawTelescopeN2.
Print Assumptions RawTelescopeN2.indices.
