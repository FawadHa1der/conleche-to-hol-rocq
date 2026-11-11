(** Eta-capable formers in the final accepted block resolve their exact
    installed constructors, including new singleton structures. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockTail CoreKnot SpineModel
  CtorDataExtraction FlatBlockAccess FormerCheckFacts FormerLookupFacts AcceptedBlockMetadata
  AcceptedIndexBounds AcceptedMotiveRange CurriedFormerInstall SourceFlatPassWitness GeneralBlockConstruction
  SourceInstalledInvariant SourceDataInvariant SourceUnitCertificate SourceUnitlikeFormer UnitlikeIndexShape
  UnitTypeInvariant BlockHoleFacts EnvironmentGrowth TemporarySyntaxScopes SourceModelExtension
  SourceTableModel NullaryEtaMetadata GeneralBlockUnits SourceEtaRows SourceEtaInvariant GeneralConstructedFields.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockEtaTargets.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall.
Section Targets.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops rawp q out.
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops rawp q out result).
Local Abbreviation holes:=(GeneralBlockConstruction.holes C M H env old ops rawp q out result).
Local Abbreviation outs:=(GeneralBlockConstruction.outputs C M H env old ops rawp q out result).
Local Abbreviation dss:=(GeneralBlockConstruction.data C M H env old ops rawp q out result).
Local Abbreviation indexRows:=(GeneralBlockConstruction.index_rows C M H env old ops rawp q out result).
Local Abbreviation first:=(GeneralBlockConstruction.first C M H env old ops rawp q out result).
Local Abbreviation final:=(GeneralBlockConstruction.final C M H env old ops rawp q out result).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sorts:=(passSorts q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Definition facts:=GeneralBlockConstruction.source C M H env old ops rawp q out result.
Local Definition block_run:=SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ facts.
Local Definition context_run:=SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts.
Local Definition alignment:=SourceFlatPassWitness.alignment _ _ _ _ _ _ _ _ facts.
Local Definition groups_run:=SourceFlatPassWitness.groups _ _ _ _ _ _ _ _ facts.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Hypothesis old_installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis accepted:checkBlock ops env decl rawp=ret out.
Lemma unique:NoDup(ctxNames ctx).
Proof.
  destruct(checkBlock_run _ _ _ _ _ accepted)as[hc[hn rest]].
  exact(SourceFlatPassWitness.names_unique _ _ _ _ _ _ _ _ facts hn).
Qed.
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
    destruct(GeneralBlockConstruction.constructor_values C M H env old ops rawp q out result m[(ctor,nf)]hcs 0 ctor nf eq_refl)
      as[hc hvalue].
    exists ctor,(ctxNumParams ctx),nf;rewrite hctor.
    exact(SourceModelExtension.lookup _ _ _ _
      (GeneralBlockConstruction.final_growth C M H env old ops rawp q out result)_ _ hc).
  - rewrite(old_former name hout)in first_lookup.
    destruct(SourceDataInvariant.eta_targets _ _ (SourceInstalledInvariant.data C M H env old old_installed)
      name former cap first_lookup heta hn)as[ctor[np[nf hc]]].
    exists ctor,np,nf;exact(SourceModelExtension.lookup _ _ _ _
      (GeneralConstructedFields.old_extension C M H env old ops rawp q out result)_ _ hc).
Qed.
End Targets.
End GeneralBlockEtaTargets.
Print Assumptions GeneralBlockEtaTargets.installed.
