(** The actual member-hole bindings provide the canonical hole-type list
    used by stored constructor readings, with exact context equality. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecCheck OpenTyping
  FlatPosMono FlatTeleAcc SourceVariableBindings SourceOpenBindings CanonicalHoleSyntax
  SpecializedTelescopeDomains FlatConstructorInstall MemberHoleAnnotations BlockHoleFacts
  FieldInvariants GeneratedRecursorLevels.
Import ListNotations.
Unset Implicit Arguments.
Module CanonicalHoleContext.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Definition types ctx holes:=FlatTelescopeAccessibility.readFields(ctxNumParams ctx)(map fvarTypeD holes).
Theorem context:forall ctx holes,length(ctxParams ctx)=ctxNumParams ctx->
  SourceVariableBindings.ContextOf(ctxParams ctx++holes)=
    rev(FlatTelescopeAccessibility.readFields 0(map fvarTypeD(ctxParams ctx))++types ctx holes).
Proof.
  intros ctx holes len;unfold SourceVariableBindings.ContextOf,types.
  rewrite map_app,GeneratedRecursorLevels.readFields_append,length_map,len;reflexivity.
Qed.
Theorem parameters:forall np cty vars tail fs rest,
  hasFvar cty=false->bvarBound cty=0->openPisAtFvars np cty 0=Some(vars,tail)->
  InductiveBlocks.stripPis np cty=Some(fs,rest)->
  FlatTelescopeAccessibility.readFields 0(map fvarTypeD vars)=fs.
Proof.
  intros np cty vars tail fs rest closed bounded opened strip.
  pose proof(FlatConstructorInstallation.hasFvar_range cty closed)as free.
  rewrite(SpecializedTelescopeDomains.opened_domains np cty 0 vars tail opened ltac:(split;lia)fs rest strip).
  apply SpecializedTelescopeDomains.closeFields_no_free.
  apply(SpecializedTelescopeDomains.strip_scoped np cty fs rest strip 0 0);lia.
Qed.
Theorem holes:forall ctx hs,
  length(ctxParams ctx)=ctxNumParams ctx->SourceOpenBindings.Bound(ctxParams ctx)->nestHoles ctx=Some hs->
  (forall m cv caps,m<length(ctxNames ctx)->ctxFind ctx(nth m(ctxNames ctx)NAnon)=Some(CIInd cv caps)->hasFvar(cv_type cv)=false)->
  length(types ctx hs)=length(ctxNames ctx) /\
  forall m,m<length(ctxNames ctx)->exists cv caps ty,
    ctxFind ctx(nth m(ctxNames ctx)NAnon)=Some(CIInd cv caps) /\
    instPisWith(nestPhs(ctxNumParams ctx))(cv_type cv)=Some ty /\
    readAt(ctxNumParams ctx+m)ty=nth m(types ctx hs)(ESort LZero).
Proof.
  intros ctx hs len bound run closed;destruct(BlockHoleFacts.nestHoles_vars ctx hs run)as[count entries].
  split;[unfold types;rewrite FieldInvariants.ConstructorFieldInvariants.readFields_length,length_map;exact count|].
  intros m inside;destruct(entries m inside)as[annotation item].
  destruct(MemberHoleAnnotations.hole_entry ctx hs run m _ item)as[cv[caps[ty[inside'[found[special equal]]]]]].
  inversion equal;subst annotation.
  destruct(CanonicalHoleSyntax.specialized(ctxParams ctx)(cv_type cv)ty bound(closed m cv caps inside found)special)
    as[canon readings].
  exists cv,caps,(GeneratedRecursorCheck.eraseFVarTys ty);split;[exact found|split;[rewrite len in canon;exact canon|]].
  rewrite readings;unfold types.
  assert(raw:nth_error(map fvarTypeD hs)m=Some ty)by(rewrite nth_error_map,item;reflexivity).
  symmetry;apply nth_error_nth.
  exact(FieldInvariants.ConstructorFieldInvariants.readFields_nth _ (ctxNumParams ctx)m ty raw).
Qed.
End CanonicalHoleContext.
Print Assumptions CanonicalHoleContext.holes.
