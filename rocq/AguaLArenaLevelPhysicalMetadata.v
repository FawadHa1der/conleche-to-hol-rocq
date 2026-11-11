(** Successful finite graph views agree with the actual metadata reader.
    The representation boundary is fully decoded rather than assumed. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaHandleWords
  AguaLArenaHandleBitOps AguaLArenaHandleNarrowEta AguaLArenaHandleTagTable
  AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelPhysical
  AguaLArenaLevelNodeMetadata.
Import X64Words AguaL AguaLArenaHandle AguaLArenaHandleWords
  AguaLArenaHandleBitOps AguaLArenaHandleNarrowEta AguaLArenaHandleTagTable
  AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelPhysical
  AguaLArenaLevelNodeMetadata.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelPhysicalMetadata.
Local Opaque U W.
Theorem level_view_metadata graph m h node d : LevelObserved graph m ->
  levelView graph h=Some (node,d) -> levelHasParam arenaTagTable m h=d.
Proof.
  intros Obs View; unfold levelView in View.
  destruct (U h <? hmodulus) eqn:Fit; [apply Z.ltb_lt in Fit|discriminate].
  destruct (isWide (@decode LevelKind h)) eqn:Shape; cbn [negb andb] in View; [discriminate|].
  destruct ((tier (@decode LevelKind h) =? 0) || levelScratchOpen graph) eqn:Open; [|discriminate].
  destruct (narrow_field_bounds LevelKind (decode h) Shape) as [G [T I]].
  assert (GW:U (W (tag (@decode LevelKind h)))=tag (@decode LevelKind h)) by
    (apply word_constant_value; unfold wordModulus; lia).
  assert (TW:U (W (tier (@decode LevelKind h)))=tier (@decode LevelKind h)) by
    (apply word_constant_value; unfold wordModulus; lia).
  assert (IW:U (W (index (@decode LevelKind h)))=index (@decode LevelKind h)) by
    (apply word_constant_value; unfold wordModulus; lia).
  rewrite <-(narrow_word_eta LevelKind h Fit Shape).
  apply (level_node_metadata (levelRowsAt graph (tier (@decode LevelKind h))) m
    (W (tag (@decode LevelKind h))) (W (tier (@decode LevelKind h)))
    (W (index (@decode LevelKind h))) node d).
  - pose proof (observed_level_tier graph m (W (tier (@decode LevelKind h))) Obs ltac:(rewrite TW; lia)) as Tier.
    now rewrite TW in Tier.
  - rewrite TW; lia.
  - rewrite IW; lia.
  - apply (observed_level_open graph m); [exact Obs|now rewrite TW].
  - now rewrite GW,IW.
Qed.
Theorem graph_metadata_physical graph m h node d : LevelObserved graph m ->
  levelView graph h=Some (node,d) -> levelHasParam arenaTagTable m h=graphHasParam graph h.
Proof.
  intros Obs View; unfold graphHasParam; rewrite View; eapply level_view_metadata; eassumption.
Qed.
Print Assumptions level_view_metadata.
End AguaLArenaLevelPhysicalMetadata.
