(** At an aligned prepared worker, the parser already excludes free
    variables. This argument works independently of the guard traversal
    and of the visibility chosen for the source environment. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex CachedGuards CachedPending
  AguaLPreparedSourceRows AguaLPendingRichQueue AguaLPendingWorker
  AguaLPendingReady AguaLPendingGuardReachable AguaLPendingParsedFvars.
Import AguaLPreparedSourceRows AguaLPendingRichQueue AguaLPendingWorker
  AguaLPendingReady AguaLPendingGuardReachable.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingGuardFvars.
Local Opaque preparedDecls.
Lemma free input user levels base m count pc entry :
  Prepared input user levels base m count ->
  at_position (preparedDecls user) pc entry ->
  hasFvar (body_expr entry) = false.
Proof.
  intros (names & lists & graph & declarations & k & signal & first & last & Parsed & _) Pos.
  exact (AguaLPendingParsedFvars.pending _ _ _ _ Parsed Pos).
Qed.
Theorem predicates input user levels base m count pc entry fe :
  Prepared input user levels base m count ->
  at_position (preparedDecls user) pc entry ->
  looseBVarsBounded 0 (body_expr entry) = true ->
  allLevelParamsDefined (cv_lparams (header entry)) (body_expr entry) = true ->
  CachedGuards.constsResolveFP (view fe entry) (body_expr entry) = true ->
  Predicates fe entry.
Proof.
  intros Prep Pos Bound Levels Constants.
  exact (conj Bound (conj (free _ _ _ _ _ _ _ _ Prep Pos) (conj Levels Constants))).
Qed.
End AguaLPendingGuardFvars.
Print Assumptions AguaLPendingGuardFvars.free AguaLPendingGuardFvars.predicates.
