(** Canonical parameter and hole frames follow from accepted former
    syntax alone. No EnvModel, type-reading service or semantic context
    premise is needed for this part of constructor normalization. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity OpenSyntaxFacts MajorPreparation SourceFrame
  FormerCheckFacts FormerLookupFacts BlockHoleFacts FlatConstructorInstall CtorDataExtraction FlatBlockAccess
  SourceOpenBindings SourceVariableBindings HoleBindingSyntax CrestBindingSyntax HoleGapPreservation.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedBlockFrames.
Import BlockInstallation BlockPositivity SourceFrame HoleGapPreservation.
Section Accepted.
Variables(ops:CheckerOps)(env0 env1:Env)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr).
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Lemma member_scope:forall m cv,nth_error cvs m=Some cv->hasFvar(cv_type cv)=false /\bvarBound(cv_type cv)=0.
Proof.
  intros m cv hm;destruct(proj2(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ accepted)))m cv hm)as[ms[hms[hr rest]]].
  pose proof(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ hr))))as hc.
  destruct(checkConstantVal_inv _ _ _ hc)as[h1[h2[h3[hb[hf rest']]]]];split;[exact hf|pose proof(FlatConstructorInstallation.bvarBound_guard _ _ hb);lia].
Qed.
Lemma first_opened:exists first tail,nth_error cvs 0=Some first /\
  openPisAtFvars(ctxNumParams ctx)(cv_type first)0=Some(ctxParams ctx,tail).
Proof.
  pose proof context_run as hr;unfold blockNestCtx in hr;apply bind_ok in hr as[cv[hc hr]];
    apply bind_ok in hr as[[ps tail][hp hr]];apply bind_ok in hr as[hs[hh hr]];inversion hr;subst ctx.
  apply unwrap_ok in hc,hp;exists cv,tail;split;[destruct cvs;exact hc|exact hp].
Qed.
Theorem parameters:SourceOpenBindings.Bound(ctxParams ctx).
Proof.
  destruct first_opened as[first[tail[hm ho]]];destruct(member_scope 0 first hm)as[hf hb].
  exact(proj1(SourceOpenBindings.closed _ _ _ _ hf hb ho)).
Qed.
Theorem bindings:SourceOpenBindings.Bound(ctxParams ctx++holes).
Proof.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[hn[hl[hp[hlen hh]]]].
  apply(HoleBindingSyntax.holes ctx holes hlen parameters);[|exact hh].
  intros m cv info hm hf;apply(member_scope m cv);eapply FormerLookupFacts.member;eassumption.
Qed.
Theorem depth:length(ctxParams ctx++holes)=hiAt ctx 0.
Proof.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[hn[hl[hp[hlen hh]]]].
  rewrite length_app,hlen,(proj1(BlockHoleFacts.nestHoles_vars _ _ hh));unfold hiAt;lia.
Qed.
Theorem parameter_gap:forall q,ctxNumParams ctx<=q->forall e,In e(ctxParams ctx)->Gap q e.
Proof.
  intros q hq e he i ty hi;pose proof(HoleBindingSyntax.frame_member _ parameters e he)as hf.
  pose proof(proj1(leaf_scoped _ _ _ _(proj1 hf)hi))as hb.
  rewrite(proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))))in hb;lia.
Qed.
Theorem crest:forall ctor nf out d,checkConstantVal ops env1 ctor=ret tt->cv_lparams ctor=ctxLps ctx->
  ConstructorDataExtraction.DatumMatches ops env1 ctx holes(ctor,nf)out d->Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros ctor nf out d hc hl[hchecked[hn[ho[ty[s[hcrest rest]]]]]];cbn[fst]in hcrest.
  rewrite hl,BlockHoleFacts.instantiateLevels_identity in hcrest.
  destruct(FlatConstructorInstallation.checkConstantVal_scope _ _ _ hc)as[hfree hbound].
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[hnames[hlps[hnp[hparams hholes]]]].
  rewrite <-depth;apply(CrestBindingSyntax.frame(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type ctor)(FlatBlockAccessibility.datumCrest d)(eq_sym(proj1(BlockHoleFacts.nestHoles_vars _ _ hholes)))).
  - rewrite hfree;lia.
  - exact hbound.
  - exact bindings.
  - exact hcrest.
Qed.
End Accepted.
End AcceptedBlockFrames.
Print Assumptions AcceptedBlockFrames.crest.
