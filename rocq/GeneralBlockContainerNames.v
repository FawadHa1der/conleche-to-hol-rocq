(** Every constructor advertised by a new inductive's stored capabilities
    resolves in the actual final environment. Old complete advertisements
    remain complete. This closes the lookup side of nested-container
    persistence, including members with no constructors. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Semantics
  BlockParts BlockInstall BlockPositivity BlockTail GeneralBlockConstruction SourceFlatPassWitness
  FormerCheckFacts FormerLookupFacts AcceptedBlockMetadata ConstructorGroupFacts UnitlikeFieldShape
  GeneralBlockUnits NullaryEtaMetadata SourceTableModel TemporarySyntaxScopes SourceModelExtension
  GeneralConstructedFields StoredContainerGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockContainerNames.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Module B:=InductiveBlocks.
Lemma advertised:forall p m rec,caps_ctors(B.blockCapsAt p m rec)=
  map(fun ca=>cv_name(fst ca))(B.ms_ctors(nth m(B.bs_members p)B.defaultMember)).
Proof.
  intros p m rec;unfold B.blockCapsAt;
    destruct(B.ms_ctors(nth m(B.bs_members p)B.defaultMember))as[|[cv nf][|ca cs]];
    reflexivity.
Qed.
Section Names.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(ops:CheckerOps)(decl:list ConstantInfo)
  (raw:B.BlockShape)(q:BlockPass)(out:Env)
  (result:GeneralBlockConstruction.Result C M H env old ops raw q out).
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops raw q out result).
Local Abbreviation holes:=(GeneralBlockConstruction.holes C M H env old ops raw q out result).
Local Abbreviation final:=(GeneralBlockConstruction.final C M H env old ops raw q out result).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sorts:=(passSorts q).
Local Abbreviation rec:=(B.blockRawRec raw).
Local Definition facts:=GeneralBlockConstruction.source C M H env old ops raw q out result.
Local Definition block_run:=SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ facts.
Local Definition context_run:=SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts.
Local Definition groups_run:=SourceFlatPassWitness.groups _ _ _ _ _ _ _ _ facts.
Hypothesis accepted:checkBlock ops env decl raw=ret out.
Hypothesis previous:StoredContainerGrowth.ConstructorNames env.
Lemma unique:NoDup(ctxNames ctx).
Proof.
  destruct(checkBlock_run _ _ _ _ _ accepted)as[hc[hn rest]].
  exact(SourceFlatPassWitness.names_unique _ _ _ _ _ _ _ _ facts hn).
Qed.
Lemma row:forall m,m<length cvs->nth_error ctors m=Some(B.ms_ctors(nth m(B.bs_members p)B.defaultMember)).
Proof.
  intros m hm;destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)as[hn[hmem more]].
  assert(hlen:length cvs=length(B.bs_members p)).
  { apply(f_equal(@length Name))in hn;unfold B.memberNames in hn;rewrite !length_map in hn;rewrite hmem;exact hn. }
  assert(hpair:nth_error(combine(B.bs_members p)cvs)m=
    Some(nth m(B.bs_members p)B.defaultMember,nth m cvs B.defaultCV)).
  { apply UnitlikeFieldShape.combine_at;apply nth_error_nth';lia. }
  rewrite(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ groups_run)),nth_error_map,hpair;reflexivity.
Qed.
Theorem installed:forall block,checkBlockTail ops block q=ret out->StoredContainerGrowth.ConstructorNames out.
Proof.
  intros block ht name former cap hf.
  assert(first_lookup:Env_find env1 name=Some(CIInd former cap)).
  { destruct(checkBlockTail_run _ _ _ _ ht)as[rows[recs[hi[hr htable]]]].
    rewrite(SourceTableModel.lookup _ _ (checkBlockTables_constants _ _ _ _ htable))in hf.
    apply GeneralBlockUnits.recursor_back in hf;exact(NullaryEtaMetadata.block_back _ _ _ _ _ _ hf). }
  pose proof(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run)as hnames.
  destruct(in_dec Name_eq_dec name(ctxNames ctx))as[hin|hout].
  - rewrite <-hnames in hin;apply in_map_iff in hin as[cv[hname hin]];subst name;apply In_nth_error in hin as[m hm].
    pose proof(AcceptedBlockMetadata.former_lookup ops env env1 raw p rec cvs ctx holes block_run context_run unique m cv hm)as hl.
    rewrite first_lookup in hl;inversion hl;subst cv cap.
    rewrite advertised;apply Forall_forall;intros n hn;apply in_map_iff in hn as[[ctor nf][<- hctor]].
    assert(hbound:m<length cvs)by(apply nth_error_Some;rewrite hm;discriminate).
    apply In_nth_error in hctor as[j hj].
    destruct(GeneralBlockConstruction.constructor_values C M H env old ops raw q out result m _ (row m hbound)j ctor nf hj)as[hc hv].
    exists(CICtor ctor(BlockPositivity.ctxNumParams ctx)nf).
    exact(SourceModelExtension.lookup _ _ _ _(GeneralBlockConstruction.final_growth C M H env old ops raw q out result)_ _ hc).
  - assert(hold:Env_find env name=Some(CIInd former cap)).
    { rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ block_run)in first_lookup.
      rewrite FormerLookupFacts.other in first_lookup by(rewrite hnames;exact hout);exact first_lookup. }
    apply Forall_forall;intros n hn;destruct(proj1(Forall_forall _ _)(previous name former cap hold)n hn)as[ci hc].
    exists ci;exact(SourceModelExtension.lookup _ _ _ _(GeneralConstructedFields.old_extension C M H env old ops raw q out result)_ _ hc).
Qed.
End Names.
End GeneralBlockContainerNames.
Print Assumptions GeneralBlockContainerNames.installed.
