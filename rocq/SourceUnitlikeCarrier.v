(** Unitlike former carriers are subsingletons in the actual source
    temporary model. The source raw-recursion flag, executed constructor
    checks, canonical frames, full-knot syntactic normalization and actual
    LFP intersection supply the proof. There is no source semantic service,
    monotone-operator or subsingleton conclusion premise. Static stored
    syntax scopes remain explicit for the complete source knot. The
    interpretation environment is separate from the checking environment,
    so this applies directly to values built in the prior model. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity CoreReduction CoreKnot CtorDataExtraction FlatBlockAccess
  Family HoleFrame IndexedCtor SourceFrame SourceScopes SourceProjectionFrames CachedStoredFrames CachedIotaFrames
  SourceShiftCalls SourceKnotShift SourceKnotGaps AcceptedNonrecursiveData NonrecursiveOperator NullaryCarrier UnitlikeFieldShape.
Import ListNotations.
Unset Implicit Arguments.
Module SourceUnitlikeCarrier.
Import BlockInstallation BlockPositivity CoreReduction CoreKnot.
Module B:=InductiveBlocks.
Module FB:=FlatBlockAccessibility.
Module HF:=MemberHoleFrames.
Section Model.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval:Name->(Name->nat)->V)(env0 env1 readEnv:Env)(phi:Name->nat)(mode:CheckMode)(fuel:nat)
  (sourceNp:nat)(sourceDecl:list ConstantInfo)(rawp p:B.BlockShape)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))(dss:list(list FB.CtorDatum))(sorts:list(list(list Level)))
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V).
Local Abbreviation ops:=(opsAt mode fuel).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation data:=(fun m=>nth m dss[]).
Local Abbreviation indices:=(HF.indices C M H cval readEnv phi u ids params).
Local Abbreviation frame:=(HF.frame C M H cval readEnv phi k u ids params).
Local Abbreviation fields:=(FB.fields ctx data).
Local Abbreviation results:=(FB.results ctx data).
Local Abbreviation op:=(IndexedConstructors.operator C M H cval readEnv phi w u indices frame fields results).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval readEnv phi w k u indices frame fields results).
Hypothesis shape_run:B.blockShape sourceNp sourceDecl=Some rawp.
Hypothesis accepted:checkBlockInds ops env0 rawp(B.blockRawRec rawp)=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(B.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Hypothesis scopes:SourceScopes.Scoped env1.
Hypothesis rules:CachedStoredFrames.RulesScope env1.
Hypothesis rhs:CachedIotaFrames.RhsScope env1.
Hypothesis projections:SourceProjectionFrames.Scoped env1.
Theorem constant:B.blockRawRec rawp=false->forall x y m,op x m=op y m.
Proof.
  intro hnr;pose proof(AcceptedNonrecursiveData.datum ops env0 env1 sourceNp sourceDecl rawp p(B.blockRawRec rawp)cvs ctx holes
    ctors outs dss sorts shape_run accepted context_run unique groups_run alignment hnr)as hd.
  eapply NonrecursiveOperator.constant with(ops:=ops)(checkEnv:=env1).
  - exact(SourceShiftCalls.normal_frames env1(pureKnot mode fuel)(SourceKnotShift.framed env1 scopes rhs projections fuel mode)).
  - exact(SourceKnotGaps.normal env1 scopes rules rhs projections mode fuel).
  - intros m d hi;exact(proj1(hd m d hi)).
  - intros m d hi;exact(proj1(proj2(hd m d hi))).
  - intros m d hi q hq hq';exact(proj2(proj2(hd m d hi))q hq).
Qed.
Theorem subsingleton:forall m,m<k->caps_unitlike(B.blockCapsAt p m(B.blockRawRec rawp))=true->forall idx x y,
  idx ∈ indices m->x ∈ P.app C M(carrier m)idx->y ∈ P.app C M(carrier m)idx->x=y.
Proof.
  intros m hm hu idx x y hi hx hy.
  pose proof(proj1(UnitlikeFieldShape.caps p m(B.blockRawRec rawp)hu))as hnr.
  pose proof(UnitlikeFieldShape.fields ops env0 env1 rawp p(B.blockRawRec rawp)cvs ctx holes ctors outs dss sorts
    accepted context_run groups_run alignment m hm hu)as hfields.
  exact(NullaryCarrier.subsingleton C M H cval readEnv phi w k u indices frame fields results(constant hnr)m hm hfields idx x y hi hx hy).
Qed.
End Model.
End SourceUnitlikeCarrier.
Print Assumptions SourceUnitlikeCarrier.subsingleton.
