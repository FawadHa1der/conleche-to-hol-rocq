(** Actual indexed projection-table validation and insertion leave the
    cache unchanged and return exactly the source table environment. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockTail SourceIndex
  CachedState CachedGuards CachedBlockOps CachedBlockTail CachedPureEffects CachedMappedEffects.
Import ListNotations.
Unset Implicit Arguments.
Module CachedTableEffects.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall CachedState CachedPureEffects CachedMappedEffects.
Module B:=InductiveBlocks.
Module K:=CachedBlockTail.
Theorem table:forall t c lps np nf sort guards cv env,
  Mapped SourceIndex.make(K.checkStructProjTable t c lps np nf sort guards cv(SourceIndex.make env))
    (checkStructProjTable t c lps np nf sort guards cv env).
Proof.
  intros;unfold K.checkStructProjTable,checkStructProjTable.
  apply left;[apply lifts|intro bodies].
  assert(he:forall xs,forallb(fun b=>negb(hasFvar b)&&allLevelParamsDefined lps b&&
    CachedGuards.constsResolveFP(SourceIndex.make env)b&&looseBVarsBounded(np+1)b)xs=
    forallb(fun b=>negb(hasFvar b)&&allLevelParamsDefined lps b&&constsResolve env b&&looseBVarsBounded(np+1)b)xs).
  { intro xs;induction xs as[|x xs ih];[reflexivity|];cbn[forallb];rewrite(CachedGuards.resolution_corresponds _ env(SourceIndex.make_find env)),ih;reflexivity. }
  rewrite he,SourceIndex.make_find,SourceIndex.make_table.
  apply left;[apply lifts|intro];apply left;[apply lifts|intro];apply left;[apply lifts|intro].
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
End CachedTableEffects.
Print Assumptions CachedTableEffects.tables.
