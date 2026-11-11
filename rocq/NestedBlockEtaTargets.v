(** Eta-capable formers in the final accepted block resolve their exact
    installed constructors, including new singleton structures. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockTail CoreKnot SpineModel
  CtorDataExtraction FlatBlockAccess FormerCheckFacts FormerLookupFacts AcceptedBlockMetadata
  AcceptedIndexBounds AcceptedMotiveRange CurriedFormerInstall NestedPassFacts NestedConstructorConstruction
  SourceInstalledInvariant SourceDataInvariant SourceUnitCertificate SourceUnitlikeFormer UnitlikeIndexShape
  UnitTypeInvariant BlockHoleFacts EnvironmentGrowth TemporarySyntaxScopes SourceModelExtension
  NestedStageReadings SourceTableModel NullaryEtaMetadata GeneralBlockUnits SourceEtaRows SourceEtaInvariant NestedConstructedFields.
Import ListNotations.
Unset Implicit Arguments.
Module NestedBlockEtaTargets.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall.
Section Targets.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl rawp q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl rawp q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl rawp q out result).
Local Abbreviation dss:=(NestedConstructorConstruction.data C M H env old mode fuel decl rawp q out result).
Local Abbreviation indexRows:=(NestedConstructorConstruction.index_rows C M H env old mode fuel decl rawp q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl rawp q out result).
Variable final:EnvModel out.
Hypothesis final_growth:SourceModelExtension.Holds
  (InductiveBlocks.consBlockCtors(ctxNumParams(NestedConstructorConstruction.context C M H env old mode fuel decl rawp q out result))(passCtors q)(passEnv q))
  (em_cval(NestedConstructorConstruction.middle C M H env old mode fuel decl rawp q out result))out(em_cval final).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sorts:=(passSorts q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Definition facts:=NestedConstructorConstruction.source C M H env old mode fuel decl rawp q out result.
Local Definition block_run:=NestedPassFacts.formers _ _ _ _ _ _ _ facts.
Local Definition context_run:=NestedPassFacts.context _ _ _ _ _ _ _ facts.
Local Definition alignment:=NestedPassFacts.alignment _ _ _ _ _ _ _ facts.
Local Definition groups_run:=NestedPassFacts.groups _ _ _ _ _ _ _ facts.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Hypothesis old_installed:SourceInstalledInvariant.Holds C M H env old.

Lemma unique:NoDup(ctxNames ctx).
Proof. apply NestedStageReadings.names_unique. Qed.
Lemma first_former:forall block,checkBlockTail ops block q=ret out->forall name cv caps,
  Env_find out name=Some(CIInd cv caps)->Env_find env1 name=Some(CIInd cv caps).
Proof.
  intros block ht name cv caps hf.
  destruct(checkBlockTail_run _ _ _ _ ht)as[rows[recs[hi[hr htable]]]].
  rewrite(SourceTableModel.lookup _ _ (checkBlockTables_constants _ _ _ _ htable))in hf.
  apply GeneralBlockUnits.recursor_back in hf;exact(NullaryEtaMetadata.block_back _ _ _ _ _ _ hf).
Qed.
Lemma old_former:forall name,~In name(ctxNames ctx)->Env_find env1 name=Env_find env name.
Proof.
  intros name hn;rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ block_run);apply FormerLookupFacts.other.
  rewrite(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run);exact hn.
Qed.
Theorem installed:forall block,checkBlockTail ops block q=ret out->SourceEtaInvariant.Targets out.
Proof.
  intros block ht name former cap hf heta hn.
  pose proof(first_former block ht name former cap hf)as first_lookup.
  destruct(in_dec Name_eq_dec name(ctxNames ctx))as[hin|hout].
  - destruct(SourceEtaRows.member ops env env1 rawp p isRec cvs ctx holes ctors sorts
      block_run context_run unique groups_run name former cap first_lookup hin heta)
      as[m[ms[ctor[nf[us details]]]]].
    destruct details as[hname[hcv[hms[hz[hcs[hidx[hctor[hparams[hfields hcheck]]]]]]]]].
    destruct(NestedConstructorConstruction.constructor_values C M H env old mode fuel decl rawp q out result m[(ctor,nf)]hcs 0 ctor nf eq_refl)
      as[hc hvalue].
    exists ctor,(ctxNumParams ctx),nf;rewrite hctor.
    exact(SourceModelExtension.lookup _ _ _ _
      final_growth _ _ hc).
  - rewrite(old_former name hout)in first_lookup.
    destruct(SourceDataInvariant.eta_targets _ _ (SourceInstalledInvariant.data C M H env old old_installed)
      name former cap first_lookup heta hn)as[ctor[np[nf hc]]].
    exists ctor,np,nf;exact(SourceModelExtension.lookup _ _ _ _
      (NestedConstructedFields.old_extension C M H env old mode fuel decl rawp q out result final final_growth)_ _ hc).
Qed.
End Targets.
End NestedBlockEtaTargets.
Print Assumptions NestedBlockEtaTargets.installed.
