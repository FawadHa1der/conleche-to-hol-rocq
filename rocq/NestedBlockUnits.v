(** Unitlike types in the final constructed block model are subsingletons.
    New formers use the accepted nullary carrier theorem; constructor,
    recursor and table insertion preserve every former value. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockTail CoreKnot SpineModel
  CtorDataExtraction FlatBlockAccess FormerCheckFacts FormerLookupFacts AcceptedBlockMetadata
  AcceptedIndexBounds AcceptedMotiveRange CurriedFormerInstall NestedPassFacts NestedConstructorConstruction
  SourceInstalledInvariant SourceDataInvariant SourceUnitCertificate NestedUnitlikeFormer UnitlikeIndexShape
  UnitTypeInvariant BlockHoleFacts EnvironmentGrowth TemporarySyntaxScopes SourceModelExtension
  SourceTableModel NullaryEtaMetadata GeneralBlockUnits NestedStageReadings NestedRootData NestedSemanticData.
Import ListNotations.
Unset Implicit Arguments.
Module NestedBlockUnits.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall.
Section Units.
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
  (InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q))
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
Lemma caps_params:forall m,caps_unitlike(InductiveBlocks.blockCapsAt p m isRec)=true->
  caps_unitParams(InductiveBlocks.blockCapsAt p m isRec)=ctxNumParams ctx.
Proof.
  intro m;unfold InductiveBlocks.blockCapsAt;
    destruct(InductiveBlocks.ms_ctors(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember))as[|a[|b cs]];
    cbn[caps_unitlike caps_unitParams];intro hu;try discriminate.
  symmetry;exact(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))).
Qed.
Theorem first_installed:SourceUnitCertificate.UnitTypes env1(em_cval first).
Proof.
  intros name cv caps hc hu hn phi args hlen hty x y hx hy.
  destruct(Name_mem name(ctxNames ctx))eqn:hnew.
  - apply FormerCheckFacts.name_mem_true in hnew;apply In_nth_error in hnew as[m hm].
    pose proof(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run)as hnames.
    rewrite <-hnames,nth_error_map in hm;destruct(nth_error cvs m)as[cv'|]eqn:hcv;try discriminate;inversion hm;subst name.
    pose proof(AcceptedBlockMetadata.former_lookup ops env env1 rawp p isRec cvs ctx holes block_run context_run unique m cv' hcv)as hfind.
    rewrite hc in hfind;inversion hfind;subst cv' caps.
    assert(hname:nth_error(ctxNames ctx)m=Some(cv_name cv))by(rewrite <-hnames,nth_error_map,hcv;reflexivity).
    assert(hmBound:m<length(ctxNames ctx))by(apply nth_error_Some;rewrite hname;discriminate).
    pose proof(NestedConstructorConstruction.former_values C M H env old mode fuel decl rawp q out result m(cv_name cv)hname phi)as hvalue.
    rewrite hvalue in hty,hx,hy.
    refine(NestedUnitlikeFormer.saturated C M H(em_cval old)env env1 env phi mode fuel sourceNp decl rawp p cvs ctx holes
      ctors dss sorts _ _ shape block_run context_run unique groups_run alignment
      (TemporarySyntaxScopes.scopes _ _ _ _ _ _ _ block_run(SourceInstalledInvariant.scoped C M H env old old_installed))
      (TemporarySyntaxScopes.rules _ _ _ _ _ _ _ block_run(SourceInstalledInvariant.rules C M H env old old_installed))
      (TemporarySyntaxScopes.rhs _ _ _ _ _ _ _ block_run(SourceInstalledInvariant.rhs C M H env old old_installed))
      (TemporarySyntaxScopes.projections _ _ _ _ _ _ _ block_run(SourceInstalledInvariant.table_scope C M H env old old_installed))
      m hmBound hu(fun _=>P.empty C M)(AcceptedMotiveRange.parameters cvs ctx m)args _ hty x y hx hy).
    unfold AcceptedMotiveRange.parameters.
    rewrite(UnitlikeIndexShape.parameters_length ops env env1 rawp p isRec cvs ctx holes block_run context_run m hmBound).
    rewrite(caps_params m hu)in hlen;exact hlen.
  - assert(hback:Env_find env1 name=Env_find env name).
    { rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ block_run);apply FormerLookupFacts.other.
      rewrite(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run);intro hin.
      apply FormerCheckFacts.name_mem_true in hin;congruence. }
    rewrite hback in hc.
    pose proof(proj2(EnvironmentGrowth.grows_find_value
      (NestedConstructorConstruction.first_growth C M H env old mode fuel decl rawp q out result)name hc)phi)as hv.
    rewrite hv in hty,hx,hy.
    exact(SourceDataInvariant.unit_types _ _ (SourceInstalledInvariant.data C M H env old old_installed)
      name cv caps hc hu hn phi args hlen hty x y hx hy).
Qed.
Theorem installed:forall block,checkBlockTail ops block q=ret out->
  SourceUnitCertificate.UnitTypes out(em_cval final).
Proof.
  intros block ht;apply(UnitTypeInvariant.transfer env1(em_cval first)out(em_cval final));[|exact first_installed].
  intros name cv caps hf.
  destruct(checkBlockTail_run _ _ _ _ ht)as[rows[recs[hi[hr htable]]]].
  rewrite(SourceTableModel.lookup _ _ (checkBlockTables_constants _ _ _ _ htable))in hf.
  apply GeneralBlockUnits.recursor_back in hf;apply NullaryEtaMetadata.block_back in hf.
  split;[exact hf|].
  refine(SourceModelExtension.leaf env1(em_cval first)out(em_cval final)_ name(CIInd cv caps)hf).
  eapply SourceModelExtension.trans.
  - exact(SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.middle_growth C M H env old mode fuel decl rawp q out result)).
  - exact final_growth.
Qed.
End Units.
End NestedBlockUnits.
Print Assumptions NestedBlockUnits.installed.
