(** Join the actual constructor checker and extracted positivity data to
    membership of the constructed value in its original declared body.
    No result-fit, result-head or constructor semantic kit is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleAcc HoleFrame
  FlatTeleAcc FlatBlockAccess FlatBlockValues FlatBlockTyping CtorDataExtraction
  CtorCheckFacts BlockHoleFacts AcceptedCtorReturn FormerReplacementReading.
Import ListNotations.
Unset Implicit Arguments.
Module FlatConstructorInstallation.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Lemma hasFvar_range:forall e,hasFvar e=false->fvarRange e=0.
Proof.
  induction e;intro he;simpl in he|-*;try reflexivity;try discriminate;
    repeat rewrite orb_false_iff in he;repeat match type of he with _ /\ _=>destruct he as[he ?]end;
    repeat match goal with h:_ /\ _ |- _=>destruct h end;try(rewrite IHe by assumption);try(rewrite IHe1,IHe2 by assumption);
    try(rewrite IHe3 by assumption);reflexivity.
Qed.
Lemma bvarBound_guard:forall e k,looseBVarsBounded k e=true->bvarBound e<=k.
Proof.
  induction e;intros k he;simpl in he|-*;try lia.
  - apply Nat.ltb_lt in he;lia.
  - apply andb_true_iff in he as[h1 h2];specialize(IHe1 k h1);specialize(IHe2 k h2);lia.
  - apply andb_true_iff in he as[h1 h2];specialize(IHe1 k h1);specialize(IHe2(S k)h2);lia.
  - apply andb_true_iff in he as[h1 h2];specialize(IHe1 k h1);specialize(IHe2(S k)h2);lia.
  - apply andb_true_iff in he as[h12 h3];apply andb_true_iff in h12 as[h1 h2];specialize(IHe1 k h1);specialize(IHe2 k h2);specialize(IHe3(S k)h3);lia.
  - apply IHe;exact he.
Qed.
Lemma checkConstantVal_scope:forall ops env cv,checkConstantVal ops env cv=ret tt ->
  fvarRange(cv_type cv)=0 /\ bvarBound(cv_type cv)=0.
Proof.
  intros ops env cv hc;destruct(checkConstantVal_inv ops env cv hc)as[h1[h2[h3[hb[hf rest]]]]].
  split;[apply hasFvar_range;exact hf|pose proof(bvarBound_guard(cv_type cv)0 hb);lia].
Qed.
Section Derived.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FlatBlockAccessibility.CtorDatum).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Local Abbreviation carrier:=(AcceptedInductiveValues.carrier C M H cval env phi ctx w u ids params data).
Local Abbreviation constructor:=(AcceptedInductiveValues.constructor C M H cval env phi ctx w u ids params data).
Hypothesis whnf_reading:WhnfTypeReading cval env phi ops.
Hypothesis checked:forall m,m<k ->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis scoped:forall m,m<k ->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis graded:forall m,m<k ->forall d,In d(data m)->GradedOn cval env phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis sized:forall m,m<k ->forall d,In d(data m)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi w rel(FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name ->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted_constructor_crest:forall p cvs find holes,
  blockNestCtx p cvs find=ret(ctx,holes) ->
  forall env0 cv nf cvTa c m j sort prop large cv' sorts out d,
  cv_lparams cv=ctxLps ctx->InductiveBlocks.findNameIdx(ctxNames ctx)c=Some m->nth_error(data m)j=Some d ->
  checkSumCtor ops env0 env c(ctxLps ctx)(ctxNumParams ctx)(length(ids m))sort prop large cv nf cvTa=ret(cv',sorts) ->
  ConstructorDataExtraction.DatumMatches ops env ctx holes(cv,nf)out d ->
  constructor m j ∈ interp cval env phi(frame carrier)(readAt(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
Proof.
  intros p cvs find holes hb env0 cv nf cvTa c m j sort prop large cv' sorts out d hu hm hd hc hmatch.
  destruct(AcceptedConstructorReturn.accepted_block_return p cvs find ctx holes hb ops env0 env cv nf cvTa c m(length(ids m))sort prop large cv' sorts out d hu hm hc hmatch)as[ty[hh har]].
  apply InductiveBlocks.findNameIdx_sound in hm;assert(hmk:m<k)by(apply nth_error_Some;rewrite hm;discriminate).
  exact(AcceptedConstructorTyping.constructor_mem_crest C M H cval env phi ops ctx w u ids params data whnf_reading checked scoped graded sized former_arity
    OccChoice TupleExt TreeMeta m j d ty hmk hd hh har).
Qed.
Theorem accepted_constructor_declared:forall p cvs find holes,
  blockNestCtx p cvs find=ret(ctx,holes) ->
  forall env0 cv nf cvTa c m j sort prop large cv' sorts out d pds body,
  cv_lparams cv=ctxLps ctx->InductiveBlocks.findNameIdx(ctxNames ctx)c=Some m->nth_error(data m)j=Some d ->
  checkSumCtor ops env0 env c(ctxLps ctx)(ctxNumParams ctx)(length(ids m))sort prop large cv nf cvTa=ret(cv',sorts) ->
  ConstructorDataExtraction.DatumMatches ops env ctx holes(cv,nf)out d ->
  InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type cv)=Some(pds,body) ->
  FormerReplacementReading.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)(frame carrier) ->
  constructor m j ∈ interp cval env phi
    (HoleMonotonicity.consList(map(fun a=>interp cval env phi(frame carrier)(readAt(hiAt ctx 0)a))(ctxParams ctx))(frame carrier))body.
Proof.
  intros p cvs find holes hb env0 cv nf cvTa c m j sort prop large cv' sorts out d pds body hu hm hd hc hmatch hstrip hform.
  destruct(AcceptedConstructorReturn.accepted_block_return p cvs find ctx holes hb ops env0 env cv nf cvTa c m(length(ids m))sort prop large cv' sorts out d hu hm hc hmatch)as[ty[hh har]].
  apply InductiveBlocks.findNameIdx_sound in hm;assert(hmk:m<k)by(apply nth_error_Some;rewrite hm;discriminate).
  destruct(BlockHoleFacts.blockNestCtx_shapes p cvs find ctx holes hb)as[h1[h2[h3[hplen hholes]]]].
  destruct(ConstructorCheckFacts.checkSumCtor_return ops env0 env c(ctxLps ctx)(ctxNumParams ctx)(length(ids m))sort prop large cv nf cvTa cv' sorts hc)as[he[hcv more]].
  destruct(checkConstantVal_scope ops env cv hcv)as[hfv hbv].
  destruct hmatch as[hc0[hn[hout[ti[su[hcrest hmore]]]]]];cbn[fst snd]in hcrest;rewrite hu,BlockHoleFacts.instantiateLevels_identity in hcrest.
  eapply(AcceptedConstructorTyping.constructor_mem_declared_body C M H cval env phi ops ctx w u ids params data whnf_reading checked scoped graded sized former_arity
    OccChoice TupleExt TreeMeta m j d ty hmk hd hh har(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type cv)pds body).
  - symmetry;exact(proj1(BlockHoleFacts.nestHoles_vars ctx holes hholes)).
  - exact hform.
  - exact(BlockHoleFacts.blockNestCtx_images_closed p cvs find ctx holes hb).
  - exact hfv.
  - exact hbv.
  - rewrite hplen;exact hstrip.
  - exact hcrest.
Qed.
End Derived.
End FlatConstructorInstallation.
Print Assumptions FlatConstructorInstallation.accepted_constructor_declared.
