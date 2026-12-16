(** The active table need not be the existential graph that witnessed
    a physical sort. Readback through the heap identifies the readers
    at identical budgets. At different budgets the finite name and
    level interpretations remain unique. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameStores
  AguaLArenaNameLevelInvariant AguaLArenaNameGraphExtension
  AguaLArenaNameMemoryReadback AguaLArenaNameMemorySyntax
  AguaLArenaNameMemoryExtension AguaLArenaLevelGraph
  AguaLArenaLevelGraphExtension AguaLArenaLevelStores AguaLArenaLevelSyntax
  AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof
  AguaLArenaLevelPhysicalNodes AguaLArenaPhysicalLevelDenotation
  AguaLFrontLevelMeaning AguaLPendingReadbackGrowth AguaLPendingCoreCalls.
Import X64Words AguaL AguaLArenaNameStores AguaLArenaNameLevelInvariant
  AguaLArenaNameGraphExtension AguaLArenaNameMemoryReadback
  AguaLArenaNameMemorySyntax AguaLArenaNameMemoryExtension
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelStores
  AguaLArenaLevelSyntax AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof
  AguaLArenaLevelPhysicalNodes AguaLArenaPhysicalLevelDenotation
  AguaLFrontLevelMeaning AguaLPendingReadbackGrowth AguaLPendingCoreCalls.
Unset Implicit Arguments.
Module AguaLPendingGuardLevels.

Local Opaque U W levelView physicalLevelView denotePhysicalLevel denoteLevel denoteMemoryName.

Lemma agree levels m x u :
  LevelStores levels m -> PhysicalLevel m x u -> FrontLevelMeaning levels m x u.
Proof.
  intros Stores (other & Other & nf & lf & Read).
  exists nf,lf.
  rewrite <- (physical_level_syntax_readback levels m nf Stores lf x),
    (physical_level_syntax_readback other m nf Other lf x).
  exact Read.
Qed.

Lemma node levels m x v :
  LevelStores levels m -> physicalLevelView m x = Some v ->
  exists d, levelView levels x = Some (v,d).
Proof.
  intros Stores View. rewrite (physical_level_view_stores _ _ _ Stores) in View.
  destruct (levelView levels x) as [[n d]|] eqn:Read; [|discriminate].
  cbn [option_map fst] in View. injection View as Same. subst n.
  exists d. reflexivity.
Qed.

Lemma common names levels m nf lf x tree more :
  NameStores names m -> nf <= more ->
  denoteLevel Syntax.Name (denoteMemorySyntaxName m nf) levels lf x = Some tree ->
  LevelDenotes Syntax.Name (denoteMemorySyntaxName m more) levels x tree.
Proof.
  intros Stores Bound Read.
  assert (Names : forall h n, denoteMemorySyntaxName m nf h = Some n ->
      denoteMemorySyntaxName m more h = Some n).
  { intros h n H. unfold denoteMemorySyntaxName in H |- *.
    destruct (denoteMemoryName m nf h) as [t|] eqn:At; [|discriminate].
    rewrite (name_memory_mono names m nf more h t Stores Bound At). exact H. }
  apply (denote_level_sound Syntax.Name (denoteMemorySyntaxName m more) levels lf x tree).
  exact (level_tree _ _ levels levels Names (fun _ _ _ H => H) lf x tree Read).
Qed.

Theorem unique names levels m x u v :
  NameStores names m ->
  FrontLevelMeaning levels m x u -> FrontLevelMeaning levels m x v -> u = v.
Proof.
  intros Stores (nf & lf & Read) (nf' & lf' & Read').
  unfold denoteSyntaxLevel in Read,Read'.
  destruct (denoteLevel Syntax.Name (denoteMemorySyntaxName m nf) levels lf x)
    as [a|] eqn:A; [|discriminate].
  destruct (denoteLevel Syntax.Name (denoteMemorySyntaxName m nf') levels lf' x)
    as [b|] eqn:B; [|discriminate].
  pose proof (common names levels m nf lf x a (Nat.max nf nf')
    Stores (Nat.le_max_l _ _) A) as Left.
  pose proof (common names levels m nf' lf' x b (Nat.max nf nf')
    Stores (Nat.le_max_r _ _) B) as Right.
  pose proof (level_denotes_unique _ _ _ _ _ _ Left Right) as Same. subst b.
  rewrite Read in Read'. injection Read' as Eq. exact Eq.
Qed.

Theorem retained old levels before names later m x u v :
  NameLevelInvariant old levels before -> NameLevelInvariant names later m ->
  NameViewsExtend old names -> LevelViewsExtend levels later ->
  FrontLevelMeaning levels before x u -> PhysicalLevel m x v -> u = v.
Proof.
  intros Start Now Names Nodes (nf & lf & Read) Seen.
  apply (unique names later m x u v (invariant_names _ _ _ Now));
    [|exact (agree _ _ _ _ (invariant_levels _ _ _ Now) Seen)].
  exists nf,lf. unfold denoteSyntaxLevel in Read |- *.
  destruct (denoteLevel Syntax.Name (denoteMemorySyntaxName before nf) levels lf x)
    as [tree|] eqn:Tree; [|discriminate].
  assert (Same : forall h n, denoteMemorySyntaxName before nf h = Some n ->
      denoteMemorySyntaxName m nf h = Some n).
  { intros h n. exact (name_memory_syntax_extend _ _ _ _ nf h n
      (invariant_names _ _ _ Start) (invariant_names _ _ _ Now) Names). }
  rewrite (level_tree _ _ _ _ Same Nodes _ _ _ Tree). exact Read.
Qed.
End AguaLPendingGuardLevels.
Print Assumptions
  AguaLPendingGuardLevels.agree
  AguaLPendingGuardLevels.node
  AguaLPendingGuardLevels.unique
  AguaLPendingGuardLevels.retained.
