(** The retained checked declaration constructs declared-universe support
    for its named former in the final installed model. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot NestedConstructorConstruction NestedStageReadings
  NestedStoredDatum NestedStoredSyntax StoredLfpDatum StoredFormerLevels SourceModelExtension DeclaredValueLevels
  SourceInstalledInvariant AcceptedBlockMetadata AcceptedDeclaredSupport NestedPassFacts FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredLevels.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Support.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl rawp q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl rawp q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl rawp q out result).
Local Abbreviation final:=(NestedConstructorConstruction.middle C M H env old mode fuel decl rawp q out result).
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation datum:=(NestedStoredDatum.datum C M H env old mode fuel decl rawp q out result).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Theorem constructed:StoredFormerLevels.Holds env2(em_cval final)datum.
Proof.
  intros m hm.
  assert(hn:nth_error(ctxNames ctx)m=Some(StoredLfpDatum.member datum m))by(apply nth_error_nth';exact hm).
  pose proof(NestedConstructorConstruction.source C M H env old mode fuel decl rawp q out result)as facts.
  pose proof(NestedPassFacts.formers _ _ _ _ _ _ _ facts)as former_run.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ facts)as context_run.
  pose proof(NestedStageReadings.names_unique C M H env old mode fuel decl rawp q out result)as unique.
  destruct(AcceptedBlockMetadata.metadata (CoreKnot.opsAt mode fuel)env(passEnv q)sourceNp decl rawp(passShape q)
    (InductiveBlocks.blockRawRec rawp)(passFormers q)ctx
    (NestedConstructorConstruction.holes C M H env old mode fuel decl rawp q out result)
    shape former_run context_run unique m _ hn)as[ci[found levels]].
  pose proof(NestedStoredSyntax.member_lookup C M H env old mode fuel decl rawp q out result m hm)as actual.
  rewrite found in actual;inversion actual;subst ci.
  exists(nth m(passFormers q)InductiveBlocks.defaultCV),
    (InductiveBlocks.blockCapsAt(passShape q)m(InductiveBlocks.blockRawRec rawp));split.
  - exact(SourceModelExtension.lookup _ _ _ _
      (SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.middle_growth C M H env old mode fuel decl rawp q out result))_ _ found).
  - intro psi;rewrite!(SourceModelExtension.leaf _ _ _ _
      (SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.middle_growth C M H env old mode fuel decl rawp q out result))_ _ found).
    cbn[toConstantVal]in levels;rewrite levels.
    rewrite!(NestedConstructorConstruction.former_values C M H env old mode fuel decl rawp q out result m _ hn).
    apply DeclaredValueLevels.former_identity.
    + exact(em_cval_congr old).
    + exact(AcceptedDeclaredSupport.sort_defined _ _ _ _ _ _ _ _ _ _ _ shape former_run context_run).
    + intros r hr;apply AcceptedIndexBounds.level_defined.
    + eapply NestedStageReadings.declared with(sourceNp:=sourceNp)(decl:=decl);eassumption.
    + exact hm.
Qed.
End Support.
End NestedStoredLevels.
Print Assumptions NestedStoredLevels.constructed.
