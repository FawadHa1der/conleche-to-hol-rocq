(** Actual accepted block and constructor rows discharge all original
    nonrecursive field-slot and crest-frame premises. Every finite datum is
    aligned with its executed constructor check; no semantic kit is given. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity SourceFrame
  FormerCheckFacts BlockHoleFacts CtorCheckFacts ConstructorGroupFacts ConstructorBatchFacts
  CtorDataExtraction RecordedConstructorChecks FlatBlockAccess AcceptedBlockMetadata
  AcceptedBlockFrames NonrecursiveCrest AcceptedNonrecursivePrefix FlatFieldGaps.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedNonrecursiveData.
Import BlockInstallation BlockPositivity SourceFrame.
Module B:=InductiveBlocks.
Module FB:=FlatBlockAccessibility.
Section Accepted.
Variables(ops:CheckerOps)(env0 env1:Env)(sourceNp:nat)(sourceDecl:list ConstantInfo)(rawp p:B.BlockShape)
  (isRec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))(dss:list(list FB.CtorDatum))
  (sorts:list(list(list Level))).
Hypothesis shape_run:B.blockShape sourceNp sourceDecl=Some rawp.
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(B.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Hypothesis nonrecursive:B.blockRawRec rawp=false.
Lemma raw_nonrecursive:B.blockRawRec p=false.
Proof.
  pose proof(proj1(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ accepted)))as hm.
  unfold B.blockRawRec,B.memberNames;rewrite hm;exact nonrecursive.
Qed.
Theorem datum:forall m d,In d(nth m dss[])->
  FB.DatumChecked ops env1 ctx d /\Frame(hiAt ctx 0)(FB.datumCrest d) /\
  forall q,ctxNumParams ctx<=q->FlatFieldGaps.PrefixGaps(FB.datumN d)q(FB.datumCrest d).
Proof.
  intros m d hd;destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)
    as[cs[os[j[cv[nf[out[hc[ho[hj[hout hdata]]]]]]]]]].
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
  rewrite <-hnp in hcheck;split;[exact(proj1 hdata)|split].
  - eapply AcceptedBlockFrames.crest;[exact accepted|exact context_run|exact unique|exact hcv|exact hl|exact hdata].
  - eapply AcceptedNonrecursivePrefix.constructor;[exact accepted|exact context_run|exact unique|exact hcheck|exact hl|exact hnr|exact hdata].
Qed.
End Accepted.
End AcceptedNonrecursiveData.
Print Assumptions AcceptedNonrecursiveData.datum.
