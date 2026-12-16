(** The real checker comparison excludes the exceptional fallback in
    either arena mode. No canonical parameter-handle comparison and
    no cross-tier key separation are assumed. *)
From Stdlib Require Import ZArith.ZArith Lists.List Strings.String.
From ConLeche Require Import Syntax LevelCompare X64Words AguaL
  AguaLArenaNameLevelState AguaLArenaLevelGraph AguaLFrontLevelMeaning
  AguaLLevelZeroSemantics AguaLLevelEquivZeroContract
  AguaLLevelOpenCases AguaLLevelOpenLeq
  AguaCheckerSourceProgram AguaCheckerTemporaryLevelNode AguaCheckerLevelCombine
  AguaCheckerLevelSimplify AguaCheckerLevelSubst AguaCheckerLevelDistribution
  AguaCheckerLevelCases AguaCheckerLevelIMax AguaCheckerLevelLeqZero
  AguaLPendingOpenLevel AguaLPendingLevelMemo AguaLPendingGuardSound.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLArenaLevelGraph
  AguaLFrontLevelMeaning AguaLLevelZeroSemantics AguaLLevelEquivZeroContract
  AguaLPendingOpenLevel AguaLPendingLevelMemo.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingGuardOpen.

Local Opaque AguaCheckerSourceProgram invoke exec run W U UniverseCompare.isEquiv.

Theorem checker fuel names levels :
  AguaLLevelOpenCases.OpenLeq AguaCheckerSourceProgram fuel names levels.
Proof.
  exact (AguaLLevelOpenLeq.level_leq_zero AguaCheckerSourceProgram
    checker_level_node_lookup checker_temporary_level_allocate_lookup
    checker_level_combine_lookup checker_level_simplify_lookup
    checker_level_subst_lookup checker_level_subsimp_lookup
    checker_level_cases_at_lookup checker_level_cases_lookup
    checker_level_dist1_lookup checker_level_dist2_lookup
    checker_level_imax_right_lookup checker_level_imax_left_lookup
    checker_level_imax_lookup checker_level_leq_lookup checker_level_rest_lookup
    fuel names levels).
Qed.

Theorem impossible names levels m u : ~ Fallback names levels m u.
Proof.
  intros [Nonzero (fuel & x & z & s & replies & after &
    _ & State & Read & Zero & Call & Answer)].
  destruct (checker fuel names levels s (W 10000) x z
    (Syntax.Level_simplify u) replies after State Read Zero Call)
    as (_ & reply & Replies & Sound).
  subst replies. exact (simplified_nonzero_not_zero u Nonzero (Sound Answer)).
Qed.

Theorem accepted fuel names levels m x z u answers next :
  NameLevelState names levels m ->
  FrontLevelMeaning levels m x u -> FrontLevelMeaning levels m z Syntax.LZero ->
  run AguaCheckerSourceProgram fuel "lvl_eq" [x;z] m = Ok (answers,next) ->
  hd (W 0) answers = W 2 -> LevelZero u.
Proof.
  intros State Input Zero Call Answer.
  destruct (reset_compare _ _ _ _ _ _ _ _ _ State Input Zero Call Answer) as [Yes|Bad].
  - exact (proj2 (level_zero_characterization u)
      (proj1 (UniverseCompare.isEquiv_zero_iff u) Yes)).
  - exfalso. exact (impossible _ _ _ _ Bad).
Qed.

Theorem inputs names levels m x u d :
  NameLevelState names levels m -> FrontLevelMeaning levels m x u ->
  levelView levels (pinned m) = Some (NodeZero,d) ->
  AguaLPendingGuardSound.Inputs m x u.
Proof.
  intros State Read Zero. exists names,levels,d.
  exact (conj State (conj Read (conj Zero (fun _ => impossible _ _ _ _)))).
Qed.
End AguaLPendingGuardOpen.
Print Assumptions
  AguaLPendingGuardOpen.checker
  AguaLPendingGuardOpen.impossible
  AguaLPendingGuardOpen.accepted
  AguaLPendingGuardOpen.inputs.
