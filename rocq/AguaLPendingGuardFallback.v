(** The real checker comparison excludes the exceptional fallback in
    either arena mode. No canonical parameter-handle comparison and
    no cross-tier key separation are assumed. *)
From Stdlib Require Import ZArith.ZArith Lists.List Strings.String.
From ConLeche Require Import Syntax LevelCompare X64Words AguaL
  AguaLArenaNameLevelInvariant AguaLArenaLevelGraph AguaLFrontLevelMeaning
  AguaLLevelZeroSemantics AguaLLevelEquivZeroContract
  AguaLLevelOpenCases AguaLLevelOpenLeq
  AguaCheckerSourceProgram AguaCheckerTemporaryLevelNode AguaCheckerLevelCombine
  AguaCheckerLevelSimplify AguaCheckerLevelSubst AguaCheckerLevelDistribution
  AguaCheckerLevelCases AguaCheckerLevelIMax AguaCheckerLevelLeqZero
  AguaLPendingOpenLevel AguaLPendingLevelMemo.
Import ListNotations X64Words AguaL AguaLArenaNameLevelInvariant AguaLArenaLevelGraph
  AguaLFrontLevelMeaning AguaLLevelZeroSemantics AguaLLevelEquivZeroContract
  AguaLPendingOpenLevel AguaLPendingLevelMemo.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingGuardFallback.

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

End AguaLPendingGuardFallback.
Print Assumptions AguaLPendingGuardFallback.checker AguaLPendingGuardFallback.impossible.
