(** Actual accepted block and constructor rows discharge all original
    nonrecursive field-slot and crest-frame premises. Every finite datum is
    aligned with its executed constructor check; no semantic kit is given. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity SourceFrame
  FormerCheckFacts BlockHoleFacts CtorCheckFacts ConstructorGroupFacts ConstructorBatchFacts
  NestedRootData NestedDataRows AcceptedBlockMetadata
  AcceptedBlockFrames NonrecursiveCrest NestedNonrecursivePrefix FlatFieldGaps
  FlatConstructorInstall CrestBindingSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module NestedNonrecursiveData.
Import BlockInstallation BlockPositivity SourceFrame.
Module B:=InductiveBlocks.
Section Accepted.
Variables(ops:CheckerOps)(env0 env1:Env)(sourceNp:nat)(sourceDecl:list ConstantInfo)(rawp p:B.BlockShape)
  (isRec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (ctors:list(list(ConstantVal*nat)))(dss:list(list NestedRootData.Datum))
  (sorts:list(list(list Level))).
Hypothesis shape_run:B.blockShape sourceNp sourceDecl=Some rawp.
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(B.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:Forall2(Forall2(NestedRootData.Matches ops env1 ctx holes))ctors dss.
Hypothesis nonrecursive:B.blockRawRec rawp=false.
Lemma raw_nonrecursive:B.blockRawRec p=false.
Proof.
  pose proof(proj1(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ accepted)))as hm.
  unfold B.blockRawRec,B.memberNames;rewrite hm;exact nonrecursive.
Qed.
Theorem datum:forall m d,In d(nth m dss[])->
  NestedRootData.Checked ops env1 ctx holes d /\Frame(hiAt ctx 0)(NestedRootData.crest d) /\
  forall q,ctxNumParams ctx<=q->FlatFieldGaps.PrefixGaps(NestedRootData.arity d)q(NestedRootData.crest d).
Proof.
  intros m d hd;destruct(NestedDataRows.datum _ _ _ _ _ _ alignment m d hd)
    as[cs[j[cv[nf[hc[hj hdata]]]]]].
  assert(hin:In(cv,nf)(concat ctors))by(apply in_concat;exists cs;split;[eapply nth_error_In;exact hc|eapply nth_error_In;exact hj]).
  assert(hl:cv_lparams cv=ctxLps ctx).
  { eapply AcceptedBlockMetadata.constructor_levels;[exact shape_run|exact accepted|exact context_run|exact groups_run|exact hin]. }
  destruct(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ groups_run)as[he hrows].
  rewrite he,nth_error_map in hc;destruct(nth_error(combine(B.bs_members p)cvs)m)as[[ms former]|]eqn:hm;try discriminate;
    inversion hc;subst cs;cbn[fst]in hj.
  destruct(AcceptedBlockMetadata.combine_nth_inv _ _ _ _ _ _ _ hm)as[hms hformer].
  destruct(hrows m ms former hm)as[ss[hss hs]].
  destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs)j cv nf hj)as[us[hus hcheck]].
  pose proof(proj1(proj2(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcheck)))as hcv.
  assert(hnr:B.piDomsMentionAny(ctxNames ctx)(cv_type cv)=false).
  { rewrite(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run));eapply NonrecursiveCrest.raw_block;
      [exact raw_nonrecursive|eapply nth_error_In;exact hms|eapply nth_error_In;exact hj]. }
  pose proof(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))))as hnp.
  destruct hdata as[source[count checked]];cbn[fst snd]in source,count.
  pose proof(proj1(proj2 checked))as crest;rewrite source in crest.
  rewrite <-hnp in hcheck;split;[exact checked|split].
  - rewrite hl,BlockHoleFacts.instantiateLevels_identity in crest.
    destruct(FlatConstructorInstallation.checkConstantVal_scope _ _ _ hcv)as[hfree hbound].
    destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[hnames[hlps[hnp'[hparams hholes]]]].
    rewrite <-(AcceptedBlockFrames.depth env1 p cvs ctx holes context_run).
    apply(CrestBindingSyntax.frame(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type cv)(NestedRootData.crest d)(eq_sym(proj1(BlockHoleFacts.nestHoles_vars _ _ hholes)))).
    + rewrite hfree;lia.
    + exact hbound.
    + exact(AcceptedBlockFrames.bindings _ _ _ _ _ _ _ _ _ accepted context_run unique).
    + exact crest.
  - rewrite count;eapply NestedNonrecursivePrefix.constructor;[exact accepted|exact context_run|exact unique|exact hcheck|exact hl|exact hnr|exact crest].
Qed.
End Accepted.
End NestedNonrecursiveData.
Print Assumptions NestedNonrecursiveData.datum.
