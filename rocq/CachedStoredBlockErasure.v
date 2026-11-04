(** The stored recursor records are constructed from the pre-push
    index, and structure projection-table insertion preserves pure results. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockTail
  SourceIndex CachedState CachedGuards CachedBlockOps CachedBlockTail CachedBlockErasure CachedMappedErasure.
Import ListNotations.
Unset Implicit Arguments.
Module CachedStoredBlockErasure.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall CachedState CachedBlockErasure CachedMappedErasure.
Module B:=InductiveBlocks.
Module K:=CachedBlockTail.
Lemma k_flag:forall f g,(forall n,f n=g n)->forall c,recRuleKOf f c=recRuleKOf g c.
Proof.
  intros f g he c;unfold recRuleKOf;rewrite he;destruct(g c)as[ci|];[destruct ci as[cv|cv v h|cv|cv caps|cv np nf|cv mi rp rs]|];try reflexivity.
  destruct(getAppFn(piResult(cv_type cv)));try reflexivity;rewrite he;reflexivity.
Qed.
Lemma eta_flag:forall f g,(forall n,f n=g n)->forall c,recRuleEtaOf f c=recRuleEtaOf g c.
Proof.
  intros f g he c;unfold recRuleEtaOf;rewrite he;destruct(g c)as[ci|];[destruct ci as[cv|cv v h|cv|cv caps|cv np nf|cv mi rp rs]|];try reflexivity.
  destruct(getAppFn(piResult(cv_type cv)));try reflexivity;rewrite he;reflexivity.
Qed.
Lemma rules:forall f g,(forall n,f n=g n)->forall np cs rhs,sumRules f np cs rhs=sumRules g np cs rhs.
Proof.
  intros f g he np cs;induction cs as[|[cv nf]cs ih];intros[|rhs rest];cbn[sumRules];try reflexivity.
  rewrite(k_flag f g he),(eta_flag f g he),ih;reflexivity.
Qed.
Lemma stored:forall f g,(forall n,f n=g n)->forall cv rp m rhs,tgtStoredRules f cv rp m rhs=tgtStoredRules g cv rp m rhs.
Proof. intros;unfold tgtStoredRules;rewrite(rules f g H);reflexivity. Qed.
Lemma records:forall f g,(forall n,f n=g n)->forall p out i,K.blockRecInfos f p i out=K.blockRecInfos g p i out.
Proof.
  intros f g he p out;induction out as[|[cv[m rhs]]out ih];intro i;cbn[K.blockRecInfos];[reflexivity|].
  rewrite(stored f g he),ih;reflexivity.
Qed.
Theorem recursors:forall p out i env,
  K.pushAll(K.blockRecInfos(SourceIndex.find(SourceIndex.make env))p i out)(SourceIndex.make env)=
    SourceIndex.make(consBlockRecsT(Env_find env)p i out env).
Proof. intros;rewrite(records _ _(SourceIndex.make_find env));apply K.recursors_make. Qed.
Theorem table:forall t c lps np nf sort guards cv env,
  Mapped SourceIndex.make(K.checkStructProjTable t c lps np nf sort guards cv(SourceIndex.make env))
    (checkStructProjTable t c lps np nf sort guards cv env).
Proof.
  intros;unfold K.checkStructProjTable,checkStructProjTable.
  apply left;[apply unwrap|intro bodies].
  assert(he:forall xs,forallb(fun b=>negb(hasFvar b)&&allLevelParamsDefined lps b&&
    CachedGuards.constsResolveFP(SourceIndex.make env)b&&looseBVarsBounded(np+1)b)xs=
    forallb(fun b=>negb(hasFvar b)&&allLevelParamsDefined lps b&&constsResolve env b&&looseBVarsBounded(np+1)b)xs).
  { intro xs;induction xs as[|x xs ih];[reflexivity|];cbn[forallb];rewrite(CachedGuards.resolution_corresponds _ env(SourceIndex.make_find env)),ih;reflexivity. }
  rewrite he,SourceIndex.make_find,SourceIndex.make_table.
  apply left;[apply guard|intro];apply left;[apply guard|intro];apply left;[apply guard|intro].
  rewrite SourceIndex.table_make;apply returns.
Qed.
Theorem tables:forall p entries env,
  Mapped SourceIndex.make(K.checkBlockTables p entries(SourceIndex.make env))(checkBlockTables p entries env).
Proof.
  intros p entries;induction entries as[|[ms[cs sorts]]entries ih];intro env;cbn[K.checkBlockTables checkBlockTables];[apply returns|].
  apply mapped with(f:=SourceIndex.make);[|apply ih].
  destruct cs as[|[cv nf][|c cs]];try apply returns.
  destruct sorts as[|us[|u sorts]];try apply returns.
  destruct(Nat.eqb(B.ms_nIdx ms)0);[apply table|apply returns].
Qed.
End CachedStoredBlockErasure.
Print Assumptions CachedStoredBlockErasure.recursors.
Print Assumptions CachedStoredBlockErasure.tables.
