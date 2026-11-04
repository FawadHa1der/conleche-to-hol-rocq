(** Executed constructor checks and the raw nonrecursion predicate give
    absent member slots in the exact crest telescope. Parameters and
    original closedness are recovered from actual former/constructor runs. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity ParameterReading
  BlockHoleFacts CtorCheckFacts FlatConstructorInstall CtorDataExtraction FlatBlockAccess
  AcceptedBlockFrames NonrecursiveCrest FlatFieldGaps.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedNonrecursivePrefix.
Import BlockInstallation BlockPositivity.
Module B:=InductiveBlocks.
Module FB:=FlatBlockAccessibility.
Lemma after_parameters:forall args n e fs body out,B.stripPis(length args+n)e=Some(fs,body)->
  instPisWith args e=Some out->exists ds tail,B.stripPis n out=Some(ds,tail).
Proof.
  induction args as[|a args ih];intros n e fs body out hs ho.
  - cbn[instPisWith]in ho;inversion ho;subst;exists fs,body;exact hs.
  - destruct e;try discriminate;cbn[length Nat.add B.stripPis]in hs.
    destruct(B.stripPis(length args+n)e2)as[[gs tail]|]eqn:ht;try discriminate;inversion hs;subst fs tail.
    destruct(ParameterTelescopeReading.stripPis_instantiate1 _ _ _ _ ht a 0)as[ds hd].
    cbn[instPisWith]in ho;eapply ih;[exact hd|exact ho].
Qed.
Section Accepted.
Variables(ops:CheckerOps)(env0 env1:Env)(rawp p:B.BlockShape)(isRec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr).
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Theorem constructor:forall name lps ni s prop large ctor nf cvTa sorts out d,
  checkSumCtor ops env1 env1 name lps(ctxNumParams ctx)ni s prop large ctor nf cvTa=ret(ctor,sorts)->
  cv_lparams ctor=ctxLps ctx->B.piDomsMentionAny(ctxNames ctx)(cv_type ctor)=false->
  ConstructorDataExtraction.DatumMatches ops env1 ctx holes(ctor,nf)out d->
  forall q,ctxNumParams ctx<=q->FlatFieldGaps.PrefixGaps(FB.datumN d)q(FB.datumCrest d).
Proof.
  intros name lps ni s prop large ctor nf cvTa sorts out d hr hl hnr hd q hq.
  pose proof hr as hc;unfold checkSumCtor in hc;apply bind_ok in hc as[[][hcheck hc]];
    apply bind_ok in hc as[[bs body][hstrip hc]];apply unwrap_ok in hstrip.
  destruct(FlatConstructorInstallation.checkConstantVal_scope _ _ _ hcheck)as[hfree hbound].
  destruct hd as[hchecked[hn[ho[ty[su[hcrest more]]]]]];cbn[fst snd]in hcrest,hn.
  rewrite hl,BlockHoleFacts.instantiateLevels_identity in hcrest.
  pose proof hcrest as he;unfold nestCrest,nestCanonCrest in he;
    destruct(instPisWith(nestPhs(length(ctxParams ctx)))(cv_type ctor))as[tail|]eqn:ht;try discriminate.
  pose proof(proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))))as hparams.
  assert(hstrip':B.stripPis(length(nestPhs(length(ctxParams ctx)))+nf)(cv_type ctor)=Some(bs,body)).
  { unfold nestPhs;rewrite length_map,length_seq,hparams;exact hstrip. }
  destruct(after_parameters _ _ _ _ _ _ hstrip' ht)as[fs[last hfs]].
  destruct(NonrecursiveCrest.fields(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type ctor)(FB.datumCrest d)
    tail nf fs last q hnr ltac:(rewrite hfree;lia)hbound
    (AcceptedBlockFrames.parameter_gap _ _ _ _ _ _ _ _ _ accepted context_run unique q hq)hcrest ht hfs)as[rest[hs hg]].
  rewrite hn;eapply FlatFieldGaps.strip_gaps;[exact hs|exact hg].
Qed.
End Accepted.
End AcceptedNonrecursivePrefix.
Print Assumptions AcceptedNonrecursivePrefix.constructor.
