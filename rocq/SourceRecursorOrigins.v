(** Every final recursor is either retained from the incoming environment
    or has one of the declaration's checked recursor names. This uses the
    actual generated lists and table tail, including auxiliary classes; it
    does not identify independent checker runs or normalization tables. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax Semantics EnvExtend BlockParts BlockInstall BlockPositivity
  BlockRecursor BlockRecCheck BlockTail BlockRecursorFacts RecursorBatchFacts SourceRecursorWitness
  BlockInstallGeometry BlockRecursorGeometry SourceBasisPreservation SourceBasisStage
  TemporarySyntaxScopes SourceTableModel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRecursorOrigins.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Module B:=InductiveBlocks.
Lemma constructor_back:forall css np env name cv mi rp rules,
  Env_find(B.consBlockCtors np css env)name=Some(CIRec cv mi rp rules)->
  Env_find env name=Some(CIRec cv mi rp rules).
Proof.
  intros css np env name cv mi rp rules hf;rewrite BlockInstallGeometry.constructors_install in hf.
  destruct(SourceBasisPreservation.installed_inv _ _ _ _ hf)as[hi|ho];[|exact ho].
  unfold BlockInstallGeometry.ctorInfos in hi;apply in_map_iff in hi as[[v nf][he hi]];discriminate.
Qed.
Lemma generated_names:forall ops env p nested params table rd initial cvs block entries,
  genRecCheck ops env p nested params table rd initial cvs block=ret entries->
  map cv_name(map fst entries)=map(fun rc=>cv_name(B.rs_cvR rc))(B.bs_recs p).
Proof.
  intros ops env p nested params table rd initial cvs block entries hr.
  destruct(SourceRecursorWitness.extract _ _ _ _ _ _ _ _ _ _ _ hr)as[g[pre[gens hf]]].
  destruct hf as[hp horiginal hk helim hparams hnp hslots hlevel hn hctors hminor hformers hprefix hpvalue ht hrr].
  exact(proj1(proj2(RecursorBatchFacts.aligned _ _ _ _ _ _ _ _ _ _ _ ht hrr))).
Qed.
Lemma recursor_origin:forall entries find p i env name cv mi rp rules,
  Env_find(consBlockRecsT find p i entries env)name=Some(CIRec cv mi rp rules)->
  In name(map cv_name(map fst entries)) \/ Env_find env name=Some(CIRec cv mi rp rules).
Proof.
  intros entries find p i env name cv mi rp rules hf.
  pose proof(proj2(@Env_find_In _ name _ hf))as hname.
  rewrite BlockRecursorGeometry.installed in hf.
  destruct(SourceBasisPreservation.installed_inv _ _ _ _ hf)as[hi|ho];[left|right;exact ho].
  pose proof(BlockRecursorGeometry.member _ _ _ _ _ hi)as hc.
  change(In cv(map fst entries))in hc.
  rewrite <-hname;exact(in_map cv_name _ _ hc).
Qed.
Theorem tail:forall ops env raw q decl out,
  checkBlockInds ops env raw(B.blockRawRec raw)=ret(passEnv q,(passFormers q,passShape q))->
  checkBlockTail ops decl q=ret out->forall name cv mi rp rules,
  Env_find out name=Some(CIRec cv mi rp rules)->
  Env_find env name=Some(CIRec cv mi rp rules) \/
  In name(map(fun rc=>cv_name(B.rs_cvR rc))(B.bs_recs(passShape q))).
Proof.
  intros ops env raw q decl out former ht name cv mi rp rules hf.
  destruct(checkBlockTail_run _ _ _ _ ht)as[rows[entries[hi[hr htable]]]].
  rewrite(SourceTableModel.lookup _ _ (checkBlockTables_constants _ _ _ _ htable))in hf.
  destruct(recursor_origin _ _ _ _ _ _ _ _ _ _ hf)as[hn|ho].
  - right;rewrite <-(generated_names _ _ _ _ _ _ _ _ _ _ _ hr);exact hn.
  - left;apply constructor_back in ho.
    rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ former)in ho.
    exact(TemporarySyntaxScopes.recursor_back _ _ _ _ _ _ _ _ _ _ ho).
Qed.
End SourceRecursorOrigins.
Print Assumptions SourceRecursorOrigins.tail.
