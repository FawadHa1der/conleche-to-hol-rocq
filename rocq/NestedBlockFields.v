(** The final source block model satisfies every visible constructor-field
    reduction equation. New table entries are traced to checked source
    constructors; old entries use the retained semantic extension. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge CoreKnot Syntax Semantics BlockParts BlockInstall BlockPositivity BlockRecursor BlockTail
  NestedPassFacts NestedConstructorConstruction NestedConstructedFields SourceTableOrigins SourceTableModel
  SourceProjectionFields SourceProjectionInvariant SourceModelExtension SourceTablePresence SourceResolutionExtension
  TemporarySyntaxScopes BlockProjectionScopes ResolvedReading SourceConstructorFields.
Import ListNotations.
Unset Implicit Arguments.
Module NestedBlockFields.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall.
Section Fields.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Variable final:EnvModel out.
Hypothesis final_growth:SourceModelExtension.Holds
  (InductiveBlocks.consBlockCtors(ctxNumParams(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result))(passCtors q)(passEnv q))
  (em_cval(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result))out(em_cval final).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Hypothesis old_fields:SourceProjectionFields.Holds env(em_cval old).
Hypothesis names:SourceProjectionInvariant.ConstructorNames env.
Hypothesis presence:SourceTablePresence.Holds env.
Theorem installed:forall block,checkBlockTail ops block q=ret out->SourceProjectionFields.Holds out(em_cval final).
Proof.
  intros block ht n i entry he phi us xs hu hx hi hfire hslots hne.
  destruct(checkBlockTail_run _ _ _ _ ht)as[indexRows[recs[hirows[hrec htable]]]].
  destruct(SourceTableOrigins.batch _ _ _ _ htable n i entry he)as[hold|[ms[cv[nf[sorts[hin[hctor[hnp hnf]]]]]]]].
  - pose proof(NestedConstructedFields.old_extension C M H env old mode fuel decl raw q out result final final_growth)as ext.
    assert(hback:Env_findProj env n i=Some entry).
    { eapply SourceResolutionExtension.projection_back;[| |exact presence|exact hold].
      - intros name ci hf.
        pose proof(SourceModelExtension.lookup _ _ _ _ ext name ci hf)as hfinal.
        rewrite <-(SourceTableModel.lookup _ _ (checkBlockTables_constants _ _ _ _ htable)name);exact hfinal.
      - rewrite BlockProjectionScopes.recursor_tables,InductiveBlocks.consBlockCtors_tables.
        pose proof(NestedPassFacts.formers _ _ _ _ _ _ _ (NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result))as hformers.
        rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ hformers);apply InductiveBlocks.consBlockInds_tables. }
    destruct(ResolvedReading.resolved_find env _ (names n i entry hback))as[ctor hc].
    rewrite(SourceProjectionInvariant.head _ _ _ _ ext _ _ hc)in hslots,hne|-*.
    exact(old_fields n i entry hback phi us xs hu hx hi hfire hslots hne).
  - apply in_combine_r in hin;apply in_combine_l in hin;apply In_nth_error in hin as[m hm].
    rewrite hctor in hne|-*;rewrite hnp,hnf in hx;rewrite hnf in hi;rewrite hnp.
    exact(NestedConstructedFields.final_law C M H env old mode fuel decl raw q out result final final_growth m[(cv,nf)]hm 0 cv nf eq_refl
      phi us xs i hx hi hne).
Qed.
End Fields.
End NestedBlockFields.
Print Assumptions NestedBlockFields.installed.
