(** All declaration-parameter support used by the frozen inductive
    values follows from the actual raw block guard, checked stored types
    and checked retained constructor outputs. No semantic level-support
    certificate is required from the caller. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping FlatPosMono FlatTeleAcc FlatBlockAccess CtorDataExtraction FormerCheckFacts AcceptedParameterFit
  AcceptedBlockMetadata BlockHoleFacts SourceClaims SourceDeclaration ConstructorGroupFacts
  DeclaredValueLevels RestrictedIndexBounds DatumDeclaredLevels RecordedConstructorChecks AbsoluteFieldChecks.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedDeclaredSupport.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Syntax.
Variables(ops:CheckerOps)(env0 env1:Env)(np:nat)(decl:list ConstantInfo)(rawp p:InductiveBlocks.BlockShape)
  (isRec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)(ids:nat->list Expr).
Hypothesis shape_run:InductiveBlocks.blockShape np decl=Some rawp.
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Theorem former:forall m cv,nth_error cvs m=Some cv->
  DeclaredValueLevels.FieldsDefined(ctxLps ctx)(FormerCheckFacts.parameters(ctxNumParams ctx)cv) /\
  DeclaredValueLevels.FieldsDefined(ctxLps ctx)(ids m).
Proof.
  intros m cv hc;destruct(proj2(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)))m cv hc)as[ms[hms[ht rest]]].
  pose proof(proj1(SourceDeclaration.checked_scope _ _ _(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ ht))))))as hd.
  rewrite(AcceptedBlockMetadata.former_levels _ _ _ _ _ _ _ _ _ _ _ shape_run block_run context_run m cv hc)in hd.
  assert(hnp:ctxNumParams ctx=InductiveBlocks.bs_nP rawp).
  { rewrite(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))));exact(proj1(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)))). }
  rewrite(index_fields m cv hc),hnp;destruct(RestrictedIndexBounds.strip_defined _ _ _ _(AcceptedParameterFit.stored_parameters _ _ _ _ _ _ ht)_ hd)as[hp hb].
  split;[exact hp|exact(proj1(DatumDeclaredLevels.mkPis_defined _ _ _ hb))].
Qed.
Theorem sort_defined:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true.
Proof.
  destruct(FormerCheckFacts.checkBlockInds_runs _ _ _ _ _ _ _ block_run)as[ms[members[cv[s[qs[h1[ht[h3[h4[h5[hp h7]]]]]]]]]]].
  assert(hcv:nth_error cvs 0=Some cv)by(rewrite h5;reflexivity).
  pose proof(proj1(SourceDeclaration.checked_scope _ _ _(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ ht))))))as hd.
  rewrite(AcceptedBlockMetadata.former_levels _ _ _ _ _ _ _ _ _ _ _ shape_run block_run context_run 0 cv hcv)in hd.
  destruct(FormerCheckFacts.checkBlockTele_telescope _ _ _ _ _ _ ht)as[hl[hi he]];rewrite he in hd.
  pose proof(proj2(DatumDeclaredLevels.mkPis_defined _ _ _(proj2(DatumDeclaredLevels.mkPis_defined _ _ _ hd))))as hs.
  assert(hsort:ctxSort ctx=InductiveBlocks.bs_resSort p).
  { pose proof context_run as hc;unfold blockNestCtx in hc;apply bind_ok in hc as[c[hcv' hc]];
      apply bind_ok in hc as[[ps body][ho hc]];apply bind_ok in hc as[holes'[hh hc]];inversion hc;reflexivity. }
  rewrite hsort,hp;exact hs.
Qed.
End Syntax.
Section Data.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(holes:list Expr)
  (ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))(dss:list(list FlatBlockAccessibility.CtorDatum)).
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env ctx holes))ctors outs dss.
Hypothesis whnf:WhnfTypeReading cval env phi ops.
Hypothesis scoped:forall m d,In d(nth m dss[])->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis abs_run:checkAbsCtorSortsAll ops env ctx ctors outs=ret tt.
Theorem datum:forall m d,In d(nth m dss[])->
  DeclaredValueLevels.FieldsDefined(ctxLps ctx)(FlatBlockAccessibility.normalFields ctx d) /\
  DeclaredValueLevels.FieldsDefined(ctxLps ctx)(FlatBlockAccessibility.resultIndices ctx d).
Proof.
  intros m d hd;destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)
    as[cs[os[j[cv[nf[out[hc[ho[hj[hout hdata]]]]]]]]]].
  eapply DatumDeclaredLevels.matched_defined with(ops:=ops)(env:=env)(cval:=cval)(phi:=phi)(holes:=holes)(ca:=(cv,nf))(out:=out);
    [exact whnf|exact hdata|exact(scoped m d hd)|].
  exact(DatumDeclaredLevels.checked_levels _ _ _ _ _(AbsoluteFieldChecks.group _ _ _ _ _ abs_run m cs os hc ho)j(cv,nf)out hj hout).
Qed.
Theorem support:forall ids pds,
  DeclaredValueLevels.FieldsDefined(ctxLps ctx)pds->
  (forall m,m<length(ctxNames ctx)->DeclaredValueLevels.FieldsDefined(ctxLps ctx)(ids m))->
  DeclaredValueLevels.Support(ctxLps ctx)ctx ids(fun m=>nth m dss[])pds.
Proof.
  intros ids pds hp hi;constructor;[exact hp|exact hi| |].
  - intros m hm fs hf;unfold FlatBlockAccessibility.fields in hf;apply in_map_iff in hf as[d[<- hd]];exact(proj1(datum m d hd)).
  - intros m hm j;unfold FlatBlockAccessibility.results;destruct(nth_error(nth m dss[])j)as[d|]eqn:hd.
    + assert(hj:j<length(nth m dss[]))by(apply nth_error_Some;rewrite hd;discriminate).
      assert(hmap:nth_error(map(FlatBlockAccessibility.resultIndices ctx)(nth m dss[]))j=Some(FlatBlockAccessibility.resultIndices ctx d))
        by(rewrite nth_error_map,hd;reflexivity).
      rewrite(nth_error_nth _ _ []hmap).
      exact(proj2(datum m d(nth_error_In _ _ hd))).
    + apply nth_error_None in hd;rewrite nth_overflow by(rewrite length_map;exact hd);intros e he;contradiction.
Qed.
End Data.
End AcceptedDeclaredSupport.
Print Assumptions AcceptedDeclaredSupport.former.
Print Assumptions AcceptedDeclaredSupport.support.
