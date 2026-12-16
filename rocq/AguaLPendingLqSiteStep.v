(** Non-calls and the one distinguished call leaf. Existing slots are
    indexed by the target graph. At a positive miss, only this miss's
    graph must be readable and extend to the target, so neither a
    future graph at the call nor a past graph at the end is required. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLBce AguaLBceFacts
  AguaLBcePostContract AguaLBcePost AguaLProtectedArray AguaLProtectedControlCell
  AguaLArenaProtectedMemos AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension
  AguaLArenaNameLevelInvariant AguaLArenaLevelPhysicalNodes AguaLArenaLevelGraph
  AguaLArenaMemoFindFunction AguaLPendingCoreCalls AguaLPendingValueCalls
  AguaLPendingLevelMemo AguaLPendingGuardOrigin AguaLPendingLqSlots
  AguaLPendingLqFrame AguaLPendingLqInvoke AguaLPendingLqArbitrary
  AguaLPendingLqSites AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaProtectedMemos
  AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension
  AguaLArenaNameLevelInvariant AguaLArenaLevelPhysicalNodes AguaLArenaLevelGraph
  AguaLArenaMemoFindFunction AguaLPendingCoreCalls AguaLPendingValueCalls
  AguaLPendingLevelMemo AguaLPendingGuardOrigin AguaLPendingLqSlots AguaLPendingLqSites.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLqSiteStep.

Local Opaque AguaCheckerSourceProgram W U add mul sub run exec memoFindModel
  physicalLevelView X64Words.eqb.

Lemma primitive_frame p fuel c s r t :
  primitive c = true ->
  step p (exec p fuel) c s = Ok (r,t) ->
  MemoFrame schema (heap s) (heap t).
Proof.
  intros Both Run. apply andb_true_iff in Both as [A C].
  assert (ClosedA : ArrayClosed 105 (fun _ => false) p).
  { intros name fd No; discriminate. }
  assert (ClosedC : ControlClosed (W 116) (fun _ => false) p).
  { intros name fd No; discriminate. }
  pose proof (post_sizes (@fsound_stepExec p fuel c s AguaLBce.empty r t
    Run (holds_empty _))) as Size.
  rewrite <- exec_unroll in Run. split.
  - exact (exec_array_preserved 105 _ p (Datatypes.S fuel) ClosedA c s r t A Run (tier0 105) eq_refl).
  - split.
    + exact (exec_control_preserved (W 116) _ p (Datatypes.S fuel) ClosedC c s r t C Run).
    + exact (proj2 Size (tier0 1)).
Qed.

Definition Source names levels m x z :=
  exists localNames localLevels u,
    NameViewsExtend localNames names /\ LevelViewsExtend localLevels levels /\
    NameLevelInvariant localNames localLevels m /\ PhysicalLevel m x u /\
    physicalLevelView m z = Some NodeZero.

Lemma positive names levels m x z k t :
  Valid m names levels z ->
  ((exists slot steps, memoFindModel schema m x z = [W 0;slot;steps]) ->
    Source names levels m x z) ->
  AguaLPendingLevelMemo.Trace k x z m t ->
  Valid t names levels z.
Proof.
  intros Good Input (n & slot & steps & _ & [Hit|[Miss ComparedAt]]).
  - destruct Hit as (_ & _ & ->). exact Good.
  - destruct (Input (ex_intro _ slot (ex_intro _ steps Miss)))
      as (localNames & localLevels & u & Names & Levels & State & Read & Zero).
    pose proof (AguaLPendingGuardOrigin.carry _ _ _ _ _ _ Names Levels
      (AguaLPendingGuardOrigin.fresh _ _ _ _ _ _ _ _ State Read Zero ComparedAt)) as OriginAt.
    destruct ComparedAt as (fuel & answers & middle & slots & writes & _ & Eq & _ & Find & _ & Put).
    exact (AguaLPendingLqInvoke.find_put fuel middle names levels z x z
      (sub (W 2) (W 1)) slots writes t
      (AguaLPendingLqFrame.framed _ _ _ _ _
        (AguaLPendingLqFrame.comparison _ _ _ _ _ _ Eq) Good)
      (fun _ _ => OriginAt) Find Put).
Qed.

Theorem comparison names levels z k x y m replies t :
  Valid m names levels z ->
  (y = z -> head_word replies = W 2 ->
    (exists slot steps, memoFindModel schema m x z = [W 0;slot;steps]) ->
    Source names levels m x z) ->
  run AguaCheckerSourceProgram k "lvl_eq_c" [x;y] m = Ok (replies,t) ->
  Valid t names levels z.
Proof.
  intros Good Input Run.
  destruct (X64Words.eqb y z && X64Words.eqb (head_word replies) (W 2)) eqn:Key.
  - apply andb_true_iff in Key as [Same Yes].
    apply X64Words.eqb_spec in Same. apply X64Words.eqb_spec in Yes. subst y.
    exact (positive _ _ _ _ _ _ _ Good (Input eq_refl Yes)
      (AguaLPendingLevelMemo.answer _ _ _ _ _ _ Run Yes)).
  - refine (AguaLPendingLqArbitrary.cached _ _ _ _ _ _ _ _ _ Good _ Run).
    intros Miss Same Yes. rewrite Same,Yes,!X64Words.eqb_refl in Key. discriminate.
Qed.
End AguaLPendingLqSiteStep.
Print Assumptions
  AguaLPendingLqSiteStep.primitive_frame
  AguaLPendingLqSiteStep.positive
  AguaLPendingLqSiteStep.comparison.
