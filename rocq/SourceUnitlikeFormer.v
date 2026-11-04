(** Saturated actual curried former values for unitlike members are
    subsingleton types. Accepted capabilities derive the empty index
    telescope. Off-domain parameter applications are handled explicitly by
    the actual holeFam law, so parameter fitting is not a caller premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity CoreKnot CtorDataExtraction FlatBlockAccess FlatBlockValues
  FormerCheckFacts HoleMono HoleFrame TupleTower SpineModel CurriedFormerInstall
  SourceScopes SourceProjectionFrames CachedStoredFrames CachedIotaFrames SourceUnitlikeCarrier UnitlikeIndexShape.
Import ListNotations.
Unset Implicit Arguments.
Module SourceUnitlikeFormer.
Import BlockInstallation BlockPositivity CoreKnot.
Module B:=InductiveBlocks.
Module FB:=FlatBlockAccessibility.
Module HF:=MemberHoleFrames.
Module HM:=HoleMonotonicity.
Section Model.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval:Name->(Name->nat)->V)(env0 env1 readEnv:Env)(phi:Name->nat)(mode:CheckMode)(fuel:nat)
  (sourceNp:nat)(sourceDecl:list ConstantInfo)(rawp p:B.BlockShape)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))(dss:list(list FB.CtorDatum))(sorts:list(list(list Level)))
  (w:nat)(u:nat->nat).
Local Abbreviation ops:=(opsAt mode fuel).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation data:=(fun m=>nth m dss[]).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs B.defaultCV)).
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
Theorem saturated:forall m,m<k->caps_unitlike(B.blockCapsAt p m(B.blockRawRec rawp))=true->forall base pds args,
  length args=length pds->
  IsTy(SpineModel.apps(CurriedFormerInstallation.curried C M H cval readEnv phi ctx w u ids data base pds m)args)->
  forall x y,x ∈ SpineModel.apps(CurriedFormerInstallation.curried C M H cval readEnv phi ctx w u ids data base pds m)args->
    y ∈ SpineModel.apps(CurriedFormerInstallation.curried C M H cval readEnv phi ctx w u ids data base pds m)args->x=y.
Proof.
  intros m hm hu base pds args hlen hty x y hx hy.
  assert(hidx:ids m=[]).
  { apply(UnitlikeIndexShape.indices ops env0 env1 rawp p(B.blockRawRec rawp)cvs ctx holes accepted context_run m hm hu). }
  destruct(HF.holeFam_full C M H cval readEnv phi pds base args
    (fun xs=>CurriedFormerInstallation.formerAt C M H cval readEnv phi ctx w u ids data(HM.consList xs base)m)hlen)
    as[[hfit happ]|[hfit[hempty|hpoint]]].
  - change(SpineModel.apps(CurriedFormerInstallation.curried C M H cval readEnv phi ctx w u ids data base pds m)args=
      CurriedFormerInstallation.formerAt C M H cval readEnv phi ctx w u ids data(HM.consList args base)m)in happ.
    rewrite happ in hx,hy;unfold CurriedFormerInstallation.formerAt,AcceptedInductiveValues.former,HF.holeVal in hx,hy;
      rewrite hidx in hx,hy;cbn[HF.holeFam]in hx,hy.
    eapply(SourceUnitlikeCarrier.subsingleton C M H cval env0 env1 readEnv phi mode fuel sourceNp sourceDecl rawp p cvs ctx holes
      ctors outs dss sorts w u ids(HM.consList args base)shape_run accepted context_run unique groups_run alignment scopes rules rhs projections m hm hu).
    + apply(HF.indices_fit C M H cval readEnv phi u ids(HM.consList args base)m[]);rewrite hidx;exact I.
    + exact hx.
    + exact hy.
  - change(SpineModel.apps(CurriedFormerInstallation.curried C M H cval readEnv phi ctx w u ids data base pds m)args=P.empty C M)in hempty.
    rewrite hempty in hx;exfalso;exact(P.not_mem_empty M H x hx).
  - change(SpineModel.apps(CurriedFormerInstallation.curried C M H cval readEnv phi ctx w u ids data base pds m)args=P.pt C M)in hpoint.
    exfalso;exact(@IsTy_ne_pt V ST _ hty hpoint).
Qed.
End Model.
End SourceUnitlikeFormer.
Print Assumptions SourceUnitlikeFormer.saturated.
