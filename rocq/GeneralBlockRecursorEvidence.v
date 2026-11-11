(** Persistent runtime evidence for the exact constructed final model.
    Name coverage comes from the actual tail and both generated-name
    theorems. The entry-specific runtime law remains explicit here and is
    supplied by the graph/K/major-preparation proofs, not by model typing. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  GeneralBlockConstruction GeneralBlockRecursorConstruction SourceFlatPassWitness
  SourceRecursorOrigins SourceRecursorEvidence SourceModelExtension EnvironmentGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockRecursorEvidence.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Section Evidence.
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
Local Abbreviation env3:=(consBlockRecsT(Env_find env2)p 0 entries env2).
Local Abbreviation model3:=(GeneralBlockRecursorConstruction.recursor_model C M H env old ops rawp q out result decl witness).
Local Abbreviation final:=(GeneralBlockConstruction.final C M H env old ops rawp q out result).
Local Abbreviation info:=(GeneralBlockRecursorConstruction.info C M H env old ops rawp q out result).
Hypothesis tail:checkBlockTail ops decl q=ret out.
Theorem coverage:forall name cv mi rp rules,Env_find out name=Some(CIRec cv mi rp rules)->
  Env_find env name=Some(CIRec cv mi rp rules) \/ exists i entry,
    nth_error entries i=Some entry /\name=cv_name(fst entry) /\CIRec cv mi rp rules=info i entry.
Proof.
  intros name cv mi rp rules hf.
  destruct(SourceRecursorOrigins.tail _ _ _ _ _ _
    (SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ (GeneralBlockConstruction.source C M H env old ops rawp q out result))
    tail _ _ _ _ _ hf)as[ho|hn];[left;exact ho|right].
  rewrite <-(SourceRecursorOrigins.generated_names _ _ _ _ _ _ _ _ _ _ _
    (GeneralBlockRecursorConstruction.generated C M H env old ops rawp q out result decl witness))in hn.
  rewrite map_map in hn;apply in_map_iff in hn as[entry[he hin]].
  apply In_nth_error in hin as[i hi].
  pose proof(proj1(GeneralBlockRecursorConstruction.assigned C M H env old ops rawp q out result decl witness i entry hi))as hc.
  pose proof(SourceModelExtension.lookup _ _ _ _
    (GeneralBlockRecursorConstruction.final_extension C M H env old ops rawp q out result decl witness)_ _ hc)as hout.
  rewrite he,hf in hout.
  assert(hrecord:CIRec cv mi rp rules=info i entry)by(congruence).
  exists i,entry;split;[exact hi|split;[exact(eq_sym he)|exact hrecord]].
Qed.
Theorem installed:
  SourceRecursorEvidence.Holds env(em_cval old)->
  (forall i cv major rhss,nth_error entries i=Some(cv,(major,rhss))->
    SourceRecursorEvidence.At out(em_cval final)(cv_name cv)cv
      (InductiveBlocks.majorIdxAt p i)(InductiveBlocks.rulePrefixAt p i)
      (tgtStoredRules(Env_find env2)cv(InductiveBlocks.rulePrefixAt p i)major rhss))->
  SourceRecursorEvidence.Holds out(em_cval final).
Proof.
  intros hold hnew name cv mi rp rules hf.
  destruct(coverage name cv mi rp rules hf)as[ho|[i[[rcv[major rhss]][hi[hn he]]]]].
  - eapply SourceRecursorEvidence.at_extension;[|exact(hold name cv mi rp rules ho)].
    eapply SourceModelExtension.trans;[|exact(GeneralBlockConstruction.final_growth C M H env old ops rawp q out result)].
    apply SourceModelExtension.grows;eapply EnvironmentGrowth.grows_trans.
    + exact(GeneralBlockConstruction.first_growth C M H env old ops rawp q out result).
    + exact(GeneralBlockConstruction.middle_growth C M H env old ops rawp q out result).
  - cbn[fst]in hn;subst name;unfold GeneralBlockRecursorConstruction.info in he;cbn[fst snd]in he.
    inversion he;subst;exact(hnew i rcv major rhss hi).
Qed.
End Evidence.
End GeneralBlockRecursorEvidence.
Print Assumptions GeneralBlockRecursorEvidence.installed.
