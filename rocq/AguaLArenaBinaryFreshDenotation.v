(** Exact fresh packed handles denote max/imax of the existing child trees.
    Fresh-row lookup and old-child preservation are proved independently. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaHandleTagTable AguaLArenaPairColumnCode AguaLArenaLevelGraph AguaLArenaLevelPhysical
  AguaLArenaLevelGraphAppend AguaLArenaLevelGraphExtension AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension
  AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction AguaLArenaLevelFreshRows AguaLArenaLevelFreshView
  AguaLArenaBinaryLevelObservation AguaLArenaBinaryCallConstruction.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandleTagTable AguaLArenaPairColumnCode
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelGraphAppend AguaLArenaLevelGraphExtension
  AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction
  AguaLArenaLevelFreshRows AguaLArenaLevelFreshView AguaLArenaBinaryLevelObservation AguaLArenaBinaryCallConstruction.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaBinaryFreshDenotation.
Definition binaryTree N (imax:bool) (a b:levelTree N) := if imax then TreeIMax a b else TreeMax a b.
Local Opaque U W.
Theorem binary_after_denotes N names graph m imax scratch a b left right :
  LevelConstructed graph -> LevelObserved graph m ->
  LevelDenotes N names graph a left -> LevelDenotes N names graph b right ->
  U (count (constructorSchema (binaryConstructor imax)) m (levelTierWord scratch))<
    nodeCapacity (constructorSchema (binaryConstructor imax)) ->
  (scratch=true -> levelScratchOpen graph=true) ->
  LevelDenotes N names (binaryAfter graph m imax scratch a b)
    (makeHandle (constructorSchema (binaryConstructor imax)) (levelTierWord scratch)
      (count (constructorSchema (binaryConstructor imax)) m (levelTierWord scratch))) (binaryTree N imax left right).
Proof.
  intros Built Obs A B Bound Open; destruct (constructed_level_invariant graph Built) as [Size Rest].
  assert (Count:U (count (constructorSchema (binaryConstructor imax)) m (levelTierWord scratch))=
    Z.of_nat (levelNodeCount (levelSelectedRows graph scratch) (binaryNode imax a b))).
  { destruct Obs as [_ [P S]]; destruct scratch,imax;
      [exact (imax_count _ _ _ S)|exact (max_count _ _ _ S)|exact (imax_count _ _ _ P)|exact (max_count _ _ _ P)]. }
  assert (Fits:U (count (constructorSchema (binaryConstructor imax)) m (levelTierWord scratch))<67108864).
  { destruct imax; exact Bound. }
  assert (View:levelView (binaryAfter graph m imax scratch a b)
    (makeHandle (constructorSchema (binaryConstructor imax)) (levelTierWord scratch)
      (count (constructorSchema (binaryConstructor imax)) m (levelTierWord scratch)))=
      Some (binaryNode imax a b,pairHasParam arenaTagTable m a b)).
  { pose proof (append_level_fresh graph scratch (binaryNode imax a b) (pairHasParam arenaTagTable m a b)
      (decode (makeHandle (constructorSchema (binaryConstructor imax)) (levelTierWord scratch)
        (count (constructorSchema (binaryConstructor imax)) m (levelTierWord scratch))))
      (count (constructorSchema (binaryConstructor imax)) m (levelTierWord scratch)) Size Count Fits Open) as Fresh.
    destruct imax; exact Fresh. }
  assert (Views:LevelViewsExtend graph (binaryAfter graph m imax scratch a b)).
  { apply level_graph_views_extend; apply append_level_graph_extend; exact Size. }
  pose proof (level_denotes_extend N names names graph _ a left (fun _ _ E=>E) Views A) as A'.
  pose proof (level_denotes_extend N names names graph _ b right (fun _ _ E=>E) Views B) as B'.
  destruct imax; [eapply denotes_imax|eapply denotes_max]; eassumption.
Qed.
Print Assumptions binary_after_denotes.
End AguaLArenaBinaryFreshDenotation.
