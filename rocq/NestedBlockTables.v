(** Final table names and constructor targets come from the actual block
    installer. Old entries retain their resolved constructors; new entries
    name exactly the singleton constructor inserted by the construction. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge CoreKnot Syntax Semantics BlockParts BlockInstall BlockPositivity BlockTail
  NestedPassFacts NestedConstructorConstruction NestedConstructedFields SourceTableOrigins SourceTableModel
  SourceProjectionInvariant SourceModelExtension SourceTablePresence SourceResolutionExtension ResolvedReading
  TemporarySyntaxScopes BlockProjectionScopes SourceTablePresenceBatch.
Import ListNotations.
Unset Implicit Arguments.
Module NestedBlockTables.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Tables.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)(rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl rawp q out).
Variable final:EnvModel out.
Hypothesis final_growth:SourceModelExtension.Holds
  (InductiveBlocks.consBlockCtors(ctxNumParams(NestedConstructorConstruction.context C M H env old mode fuel decl rawp q out result))(passCtors q)(passEnv q))
  (em_cval(NestedConstructorConstruction.middle C M H env old mode fuel decl rawp q out result))out(em_cval final).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Local Definition ext:=NestedConstructedFields.old_extension C M H env old mode fuel decl rawp q out result final final_growth.
Local Definition block_run:=NestedPassFacts.formers _ _ _ _ _ _ _
  (NestedConstructorConstruction.source C M H env old mode fuel decl rawp q out result).
Hypothesis old_presence:SourceTablePresence.Holds env.
Hypothesis old_names:SourceProjectionInvariant.ConstructorNames env.
Theorem presence:forall block,checkBlockTail ops block q=ret out->SourceTablePresence.Holds out.
Proof.
  intros block ht;destruct(checkBlockTail_run _ _ _ _ ht)as[rows[recs[hi[hr htable]]]].
  apply(SourceTablePresenceBatch.checked _ _ _ _ htable).
  intros tbl hin.
  rewrite BlockProjectionScopes.recursor_tables,InductiveBlocks.consBlockCtors_tables,
    (TemporarySyntaxScopes.output _ _ _ _ _ _ _ block_run),InductiveBlocks.consBlockInds_tables in hin.
  destruct(old_presence tbl hin)as[ci hc];exists ci.
  rewrite <-(SourceTableModel.lookup _ _ (checkBlockTables_constants _ _ _ _ htable)).
  exact(SourceModelExtension.lookup _ _ _ _ ext _ _ hc).
Qed.
Theorem constructors:forall block,checkBlockTail ops block q=ret out->SourceProjectionInvariant.ConstructorNames out.
Proof.
  intros block ht name i entry visible.
  destruct(checkBlockTail_run _ _ _ _ ht)as[rows[recs[hi[hr htable]]]].
  destruct(SourceTableOrigins.batch _ _ _ _ htable name i entry visible)
    as[hold|[ms[cv[nf[sorts[hin[hctor[hnp hnf]]]]]]]].
  - assert(hback:Env_findProj env name i=Some entry).
    { eapply SourceResolutionExtension.projection_back;[| |exact old_presence|exact hold].
      - intros n ci hf;rewrite <-(SourceTableModel.lookup _ _ (checkBlockTables_constants _ _ _ _ htable)n).
        exact(SourceModelExtension.lookup _ _ _ _ ext n ci hf).
      - rewrite BlockProjectionScopes.recursor_tables,InductiveBlocks.consBlockCtors_tables,
          (TemporarySyntaxScopes.output _ _ _ _ _ _ _ block_run);apply InductiveBlocks.consBlockInds_tables. }
    exact(ResolvedReading.resolved_extend env out(SourceModelExtension.lookup _ _ _ _ ext)_(old_names name i entry hback)).
  - apply in_combine_r in hin;apply in_combine_l in hin;apply In_nth_error in hin as[m hm].
    destruct(NestedConstructorConstruction.constructor_values C M H env old mode fuel decl rawp q out result m[(cv,nf)]hm 0 cv nf eq_refl)as[hc hv].
    rewrite hctor;unfold resolved.
    rewrite(SourceModelExtension.lookup _ _ _ _
      final_growth _ _ hc);reflexivity.
Qed.
End Tables.
End NestedBlockTables.
Print Assumptions NestedBlockTables.presence.
Print Assumptions NestedBlockTables.constructors.
