(** The retained checked declaration constructs declared-universe support
    for its named former in the final installed model. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot GeneralBlockConstruction GeneralBlockReadings
  GeneralStoredDatum GeneralStoredSyntax StoredLfpDatum StoredFormerLevels SourceModelExtension DeclaredValueLevels
  SourceInstalledInvariant FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredLevels.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Support.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops rawp q out.
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops rawp q out result).
Local Abbreviation first:=(GeneralBlockConstruction.first C M H env old ops rawp q out result).
Local Abbreviation final:=(GeneralBlockConstruction.final C M H env old ops rawp q out result).
Local Abbreviation datum:=(GeneralStoredDatum.datum C M H env old mode fuel rawp q out result).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl rawp=ret out.
Theorem constructed:StoredFormerLevels.Holds out(em_cval final)datum.
Proof.
  intros m hm.
  assert(hn:nth_error(ctxNames ctx)m=Some(StoredLfpDatum.member datum m))by(apply nth_error_nth';exact hm).
  destruct(GeneralBlockReadings.metadata C M H env old mode fuel sourceNp decl rawp q out result shape accepted m _ hn)
    as[ci[found levels]].
  pose proof(GeneralStoredSyntax.member_lookup C M H env old mode fuel decl rawp q out result accepted m hm)as actual.
  rewrite found in actual;inversion actual;subst ci.
  exists(nth m(passFormers q)InductiveBlocks.defaultCV),
    (InductiveBlocks.blockCapsAt(passShape q)m(InductiveBlocks.blockRawRec rawp));split.
  - exact(SourceModelExtension.lookup _ _ _ _
      (GeneralBlockReadings.first_extension C M H env old mode fuel rawp q out result)_ _ found).
  - intro psi;rewrite!(SourceModelExtension.leaf _ _ _ _
      (GeneralBlockReadings.first_extension C M H env old mode fuel rawp q out result)_ _ found).
    cbn[toConstantVal]in levels;rewrite levels.
    rewrite!(GeneralBlockConstruction.former_values C M H env old ops rawp q out result m _ hn).
    apply DeclaredValueLevels.former_identity.
    + exact(em_cval_congr old).
    + eapply GeneralBlockReadings.sort_declared with(sourceNp:=sourceNp)(decl:=decl);eassumption.
    + intros r hr;eapply GeneralBlockReadings.indices_declared;eassumption.
    + eapply GeneralBlockReadings.declared with(sourceNp:=sourceNp)(decl:=decl);eassumption.
    + exact hm.
Qed.
End Support.
End GeneralStoredLevels.
Print Assumptions GeneralStoredLevels.constructed.
