(** Actual universe arguments read the retained installed recursor at the
    declaration-restricted valuation. The same named head survives every
    later model extension. Universe-name equality is recovered from the
    actual generated type/rule checks. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  GeneralBlockConstruction GeneralBlockRecursorConstruction SourceRecursorWitness
  StoredRuleScopes GeneratedRecursorLevels UniverseRuleReading SourceModelExtension SourceProjectionTypes SourceProjectionInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockRuntimeHead.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Section Head.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(ops:CheckerOps)(rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:GeneralBlockConstruction.Result C M H env old ops rawp q out)(decl:list ConstantInfo)
  (witness:GeneralBlockRecursorConstruction.Witness C M H env old ops rawp q out result decl).
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops rawp q out result).
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation p:=(passShape q).
Local Abbreviation entries:=(GeneralBlockRecursorConstruction.entries C M H env old ops rawp q out result decl witness).
Local Abbreviation g:=(GeneralBlockRecursorConstruction.generator C M H env old ops rawp q out result decl witness).
Local Abbreviation pre:=(GeneralBlockRecursorConstruction.prefix C M H env old ops rawp q out result decl witness).
Local Abbreviation gens:=(GeneralBlockRecursorConstruction.signatures C M H env old ops rawp q out result decl witness).
Local Abbreviation env3:=(consBlockRecsT(Env_find env2)p 0 entries env2).
Local Abbreviation model3:=(GeneralBlockRecursorConstruction.recursor_model C M H env old ops rawp q out result decl witness).
Local Abbreviation final:=(GeneralBlockConstruction.final C M H env old ops rawp q out result).
Local Definition facts:=GeneralBlockRecursorConstruction.facts C M H env old ops rawp q out result decl witness.
Theorem levels:forall i cv major rhss,nth_error entries i=Some(cv,(major,rhss))->
  cv_lparams cv=GeneratedRecursorLevels.params p.
Proof.
  intros i cv major rhss hi;exact(proj1(StoredRuleScopes.entry _ _ _ _ _ _ _ _ _
    (SourceRecursorWitness.pins _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)i cv major rhss hi)).
Qed.
Theorem future:forall next(model:EnvModel next),
  SourceModelExtension.Holds out(em_cval final)next(em_cval model)->
  forall i cv major rhss,nth_error entries i=Some(cv,(major,rhss))->forall theta us base,
  SourceProjectionTypes.head(em_cval model)next theta(cv_name cv)us=
  interp(em_cval model3)env3(Level_substFn theta(GeneratedRecursorLevels.params p)us)base
    (EConst(cv_name cv)(map LParam(GeneratedRecursorLevels.params p))).
Proof.
  intros next model extension i cv major rhss hi theta us base.
  pose proof(proj1(GeneralBlockRecursorConstruction.assigned C M H env old ops rawp q out result decl witness i _ hi))as hc.
  pose proof(SourceModelExtension.trans _ _ _ _ _ _
    (GeneralBlockRecursorConstruction.final_extension C M H env old ops rawp q out result decl witness)extension)as he.
  rewrite(SourceProjectionInvariant.head env3(em_cval model3)next(em_cval model)he _ _ hc theta us).
  exact(UniverseRuleReading.constant env3 model3(cv_name cv)_ (GeneratedRecursorLevels.params p)theta us base base hc(levels i cv major rhss hi)).
Qed.
End Head.
End GeneralBlockRuntimeHead.
Print Assumptions GeneralBlockRuntimeHead.future.
