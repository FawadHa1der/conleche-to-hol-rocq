(** Structure eta after constructor insertion over arbitrary prior data.
    Old structures retain their full value law. A new structure has no
    visible field table yet, so the exact slot guard forces zero fields;
    accepted signature metadata and the unitlike carrier prove that case. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax SyntaxEquality Denotes Semantics BlockParts BlockInstall BlockPositivity
  EnvironmentGrowth SourceModelExtension SourceTemporaryData SourceProjectionTypes SourceProjectionInvariant
  SourceEtaValues SourceEtaInvariant SourceActiveEta SourceUnitCertificate SourceTablePresence
  NullaryValueEta NewNullaryEtaMetadata NullaryEtaMetadata TemporarySyntaxScopes FormerLookupFacts
  AcceptedNameContext MajorPreparation.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorActiveEta.
Import BlockInstallation BlockPositivity.
Module B:=InductiveBlocks.
Section Stage.
Context{V:Type}{ST:SetTheory V}.
Variables(ops:CheckerOps)(env0 env1:Env)(cval0:Name->(Name->nat)->V)(sourceNp:nat)(sourceDecl:list ConstantInfo)
  (rawp p:B.BlockShape)(isRec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (ctors:list(list(ConstantVal*nat)))(sorts:list(list(list Level))).
Hypothesis shape:B.blockShape sourceNp sourceDecl=Some rawp.
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis groups:checkBlockCtors ops env1 env1 p(combine(B.bs_members p)cvs)=ret(ctors,sorts).
Let env2:=B.consBlockCtors(ctxNumParams ctx)ctors env1.
Variable model2:EnvModel env2.
Local Abbreviation cval2:=(em_cval model2).
Hypothesis growth:EnvironmentGrowth.Grows env0 cval0 env2 cval2.
Hypothesis installed:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  Env_find env2(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf).
Hypothesis presence:SourceTablePresence.Holds env0.
Hypothesis old_targets:SourceEtaInvariant.Targets env0.
Hypothesis old_eta:SourceEtaValues.Holds env0 cval0.
Hypothesis units:SourceUnitCertificate.UnitTypes env2 cval2.
Local Definition extension:=SourceModelExtension.grows _ _ _ _ growth.
Lemma new_absent:forall name,In name(map cv_name cvs)->Env_find env0 name=None.
Proof.
  intros name hn;apply in_map_iff in hn as[cv[<- hc]].
  exact(proj1(checkConstantVal_inv _ _ _(AcceptedNameContext.stored _ _ _ _ _ _ _ accepted cv hc))).
Qed.
Lemma new_zero:forall name n,In name(map cv_name cvs)->MajorPreparation.towerSlotsAll env2 name n=true->n=0.
Proof.
  intros name[|n]hn hs;[reflexivity|].
  cbn[MajorPreparation.towerSlotsAll seq forallb]in hs.
  rewrite(proj2(SourceTemporaryData.tables env0 cval0 env2 cval2 growth presence)name 0)in hs.
  unfold Env_findProj,Env_findTable in hs;rewrite(new_absent name hn)in hs;discriminate.
Qed.
Theorem values:SourceActiveEta.Values env2 cval2.
Proof.
  intros T former caps c ctor np nf hT hc heta hname hresT hresC hlevels hslots phi us vs xs ps major
    hu hv heq hx hp hcs hts ht hm hne hmajor hparams hfields.
  destruct(in_dec Name_eq_dec T(map cv_name cvs))as[hin|hout].
  - pose proof(new_zero T _ hin hslots)as hzero.
    destruct(NewNullaryEtaMetadata.metadata ops env0 env1 sourceNp sourceDecl rawp p isRec cvs ctx holes ctors sorts
      shape accepted context_run unique groups installed T former caps hT hin heta hzero)as[hunit[hup hmeta]].
    rewrite hname in hmeta;destruct(hmeta ctor np nf hc)as[hnp[hnf[ds hsig]]];subst nf.
    rewrite Nat.add_0_r in hx.
    rewrite <-hnp,firstn_all2 in hparams by lia.
    exact(NullaryValueEta.equation env2 model2 units T former caps c ctor np ds hT hc hlevels hunit
      ltac:(rewrite hup;exact(eq_sym hnp))hresT hsig phi us vs xs ps major hu heq hx
      ltac:(rewrite hnp;exact hp)hcs hts ht hm hne hparams).
  - pose proof(NullaryEtaMetadata.block_back ctors(ctxNumParams ctx)env1 T former caps hT)as hT0.
    rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ accepted),FormerLookupFacts.other in hT0 by exact hout.
    destruct(old_targets T former caps hT0 heta hresT)as[ctor0[np0[nf0 hc0]]];rewrite hname in hc0.
    pose proof(SourceModelExtension.lookup _ _ _ _ extension c _ hc0)as hc1;rewrite hc in hc1;inversion hc1;subst ctor0 np0 nf0.
    rewrite(SourceProjectionInvariant.head env0 cval0 env2 cval2 extension c _ hc0)in hcs,hne|-*.
    rewrite(SourceProjectionInvariant.head env0 cval0 env2 cval2 extension T _ hT0)in hts,ht,hm.
    exact(old_eta T former caps c ctor np nf hT0 hc0 heta hname hresT hresC hlevels phi us vs xs ps major
      hu hv heq hx hp hcs hts ht hm hne hmajor hparams hfields).
Qed.
End Stage.
End ConstructorActiveEta.
Print Assumptions ConstructorActiveEta.values.
