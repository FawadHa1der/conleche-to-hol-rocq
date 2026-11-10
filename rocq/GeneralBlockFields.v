(** The final source block model satisfies every visible constructor-field
    reduction equation. New table entries are traced to checked source
    constructors; old entries use the retained semantic extension. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Semantics BlockParts BlockInstall BlockPositivity BlockRecursor BlockTail
  SourceFlatPassWitness GeneralBlockConstruction GeneralConstructedFields SourceTableOrigins SourceTableModel
  SourceProjectionFields SourceProjectionInvariant SourceModelExtension SourceTablePresence SourceResolutionExtension
  TemporarySyntaxScopes BlockProjectionScopes ResolvedReading SourceConstructorFields.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockFields.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall.
Module B:=InductiveBlocks.
Module R:=GeneralBlockConstruction.
Section Fields.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(ops:CheckerOps)(raw:B.BlockShape)(q:BlockPass)(out:Env)
  (result:R.Result C M H env old ops raw q out).
Local Abbreviation final:=(R.final C M H env old ops raw q out result).
Hypothesis old_fields:SourceProjectionFields.Holds env(em_cval old).
Hypothesis names:SourceProjectionInvariant.ConstructorNames env.
Hypothesis presence:SourceTablePresence.Holds env.
Theorem installed:forall block,checkBlockTail ops block q=ret out->SourceProjectionFields.Holds out(em_cval final).
Proof.
  intros block ht n i entry he phi us xs hu hx hi hfire hslots hne.
  destruct(checkBlockTail_run _ _ _ _ ht)as[indexRows[recs[hirows[hrec htable]]]].
  destruct(SourceTableOrigins.batch _ _ _ _ htable n i entry he)as[hold|[ms[cv[nf[sorts[hin[hctor[hnp hnf]]]]]]]].
  - pose proof(GeneralConstructedFields.old_extension C M H env old ops raw q out result)as ext.
    assert(hback:Env_findProj env n i=Some entry).
    { eapply SourceResolutionExtension.projection_back;[| |exact presence|exact hold].
      - intros name ci hf.
        pose proof(SourceModelExtension.lookup _ _ _ _ ext name ci hf)as hfinal.
        rewrite <-(SourceTableModel.lookup _ _ (checkBlockTables_constants _ _ _ _ htable)name);exact hfinal.
      - rewrite BlockProjectionScopes.recursor_tables,B.consBlockCtors_tables.
        pose proof(SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ (R.source C M H env old ops raw q out result))as hformers.
        rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ hformers);apply B.consBlockInds_tables. }
    destruct(ResolvedReading.resolved_find env _ (names n i entry hback))as[ctor hc].
    rewrite(SourceProjectionInvariant.head _ _ _ _ ext _ _ hc)in hslots,hne|-*.
    exact(old_fields n i entry hback phi us xs hu hx hi hfire hslots hne).
  - apply in_combine_r in hin;apply in_combine_l in hin;apply In_nth_error in hin as[m hm].
    rewrite hctor in hne|-*;rewrite hnp,hnf in hx;rewrite hnf in hi;rewrite hnp.
    exact(GeneralConstructedFields.final_law C M H env old ops raw q out result m[(cv,nf)]hm 0 cv nf eq_refl
      phi us xs i hx hi hne).
Qed.
End Fields.
End GeneralBlockFields.
Print Assumptions GeneralBlockFields.installed.
