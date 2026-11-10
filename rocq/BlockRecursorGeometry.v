(** Generated recursor storage is fresh and unique from the executed type
    checks and target-name guards, including auxiliary nested classes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockRecursorFacts RecursorBatchFacts SourceRecursorWitness SourceBasisStage
  SourceEnvironmentPrefix SourceGeneralPrefix SourceFreshBatch.
Import ListNotations.
Unset Implicit Arguments.
Module BlockRecursorGeometry.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Module B:=InductiveBlocks.
Fixpoint infos find p i entries:=match entries with[]=>[]|(cv,(m,rhss))::rest=>
  CIRec cv(B.majorIdxAt p i)(B.rulePrefixAt p i)(tgtStoredRules find cv(B.rulePrefixAt p i)m rhss)::infos find p(S i)rest end.
Lemma names:forall entries find p i,map ci_name(infos find p i entries)=map cv_name(map fst entries).
Proof. induction entries as[|[cv[m rhss]]rest ih];intros;cbn[infos map fst ci_name toConstantVal];[reflexivity|rewrite ih;reflexivity]. Qed.
Lemma installed:forall entries find p i env,consBlockRecsT find p i entries env=SourceBasisStage.installed env(infos find p i entries).
Proof. induction entries as[|[cv[m rhss]]rest ih];intros;cbn[infos consBlockRecsT SourceBasisStage.installed];[reflexivity|apply ih]. Qed.
Lemma member:forall entries find p i ci,In ci(infos find p i entries)->In(toConstantVal ci)(map fst entries).
Proof.
  induction entries as[|[cv[m rhss]]rest ih];intros find p i ci hi;cbn[infos map fst]in *;[contradiction|].
  destruct hi as[<-|hi];[left;reflexivity|right;exact(ih _ _ _ _ hi)].
Qed.
Theorem generated:forall ops env p nested params table rd initial cvs block out,
  genRecCheck ops env p nested params table rd initial cvs block=ret out->
  SourceGeneralPrefix.Extends env(consBlockRecsT(Env_find env)p 0 out env)/\
  (SourceEnvironmentPrefix.Unique env->SourceEnvironmentPrefix.Unique(consBlockRecsT(Env_find env)p 0 out env)).
Proof.
  intros ops env p nested params table rd initial cvs block out hr.
  destruct(SourceRecursorWitness.extract _ _ _ _ _ _ _ _ _ _ _ hr)as[g[pre[gens hf]]].
  destruct hf as[hp horiginal hk helim hparams hnp hslots hlevel hn hctors hminor hformers hprefix hpvalue ht hrr].
  destruct(BlockRecursorFacts.classRecTysOk_checked _ _ _ _ _ _ _ _ ht)as[hlen[hinc[hcls hgen]]].
  pose proof(proj2(BlockRecursorFacts.classRecsRulesOk_generated _ _ _ _ _ _ _ _ hrr))as he.
  rewrite firstn_all2 in he by lia.
  rewrite installed;apply SourceFreshBatch.geometry;split.
  - rewrite names,he,(RecursorBatchFacts.types_names _ _ _ _ _ _ _ _ ht);exact(RecursorBatchFacts.pins_unique _ _ hp).
  - intros ci hi;pose proof(member _ _ _ _ _ hi)as hc;rewrite he in hc.
    exact(proj1(proj1(Forall_forall _ _)hgen(toConstantVal ci)hc)).
Qed.
End BlockRecursorGeometry.
Print Assumptions BlockRecursorGeometry.generated.
