(** A successful level interner either hit a preexisting row or
    established the complete updated table for its own constructor.
    Its physical footprint protects every other level constructor. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandleTagTable AguaLArenaPairColumnCode
  AguaLArenaNullaryInternInvoke AguaLArenaPairLevelInternInvoke
  AguaLArenaExtraConstructorFrame AguaLPendingLevelLeaves
  AguaLPendingPinPushes AguaLPendingPinFootprint AguaLPendingWorkerInternerFrame
  AguaLPendingLevelZero AguaLPendingLevelMax AguaLPendingTempConstructorPath
  AguaLPendingTempParamPath AguaLPendingTempListPiStore AguaLPendingTempListPiTables
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandleTagTable AguaLArenaPairColumnCode
  AguaLArenaNullaryInternInvoke AguaLArenaPairLevelInternInvoke
  AguaLArenaExtraConstructorFrame AguaLPendingLevelLeaves
  AguaLPendingTempListPiStore AguaLPendingTempListPiTables.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiUpdate.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U exec invoke.
Lemma zero k s replies t :
  invoke P (exec P k) "intern_zero" [] s = Ok (replies,t) ->
  Before Zero (heap s) -> Before Zero (heap t).
Proof.
  intros Run (on & p & q & Start).
  destruct (nullary_intern_invoke unit word LevelKind (constructorSchema CZero) tt
    P k "intern_zero" "zero_find" "zero_push" _ s on p q replies t (W 0)
    ltac:(intros [];reflexivity) (constructor_schema_wf CZero) eq_refl
    Start AguaLPendingLevelZero.find_code AguaLPendingLevelZero.push_code
    AguaLPendingLevelZero.intern_code Run) as (_ & value & _ & Out).
  destruct Out as [(i & _ & _ & Same)|[(_ & _ & i & _ & _ & Same)|
    [(_ & _ & _ & New)|(_ & _ & _ & _ & New)]]].
  - rewrite Same. exists on,p,q. exact Start.
  - rewrite Same. exists on,p,q. exact Start.
  - do 3 eexists. exact New.
  - do 3 eexists. exact New.
Qed.
Lemma maximum k x y s replies t :
  invoke P (exec P k) "intern_max" [x;y] s = Ok (replies,t) ->
  Before Max (heap s) -> Before Max (heap t).
Proof.
  intros Run (on & p & q & Start).
  destruct (pair_level_intern_invoke LevelKind (constructorSchema CMax) 56 arenaTagTable
    P k "intern_max" "max_find" "max_push" (W 134217728) (W 2281701376)
    s x y replies t on p q (pairHasParam arenaTagTable (heap s) x y)
    (constructor_schema_wf CMax) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
    Start eq_refl AguaLPendingLevelMax.find_code AguaLPendingLevelMax.push_code
    AguaLPendingLevelMax.intern_code Run) as (_ & _ & value & _ & _ & Out).
  destruct Out as [(i & _ & _ & Same)|[(_ & _ & i & _ & _ & Same)|
    [(_ & _ & _ & New)|(_ & _ & _ & _ & New)]]].
  - rewrite Same. exists on,p,q. exact Start.
  - rewrite Same. exists on,p,q. exact Start.
  - do 3 eexists. exact New.
  - do 3 eexists. exact New.
Qed.
Lemma own f k values s replies t :
  List.length values = argc (spec f) ->
  invoke P (exec P k) (root (spec f)) values s = Ok (replies,t) ->
  Before f (heap s) -> Before f (heap t).
Proof.
  intros Size Run. destruct f.
  - destruct values as [|a rest];try discriminate Size. exact (zero _ _ _ _ Run).
  - destruct values as [|a [|b rest]];try discriminate Size.
    exact (AguaLPendingTempConstructorPath.insert_succ _ _ _ _ _ Run).
  - destruct values as [|a [|b [|c rest]]];try discriminate Size. exact (maximum _ _ _ _ _ _ Run).
  - destruct values as [|a [|b [|c rest]]];try discriminate Size.
    exact (AguaLPendingTempConstructorPath.insert_imax _ _ _ _ _ _ Run).
  - destruct values as [|a [|b rest]];try discriminate Size.
    exact (AguaLPendingTempParamPath.insert _ _ _ _ _ Run).
Qed.
Lemma distinct f g m t : f <> g ->
  AguaLPendingPinPushes.Footprint (family f) m t -> Still (spec g) m t.
Proof.
  intros Diff Frame. split.
  - apply (AguaLPendingPinFootprint.other (family f) (family g) _ _ Frame).
    destruct f,g;try discriminate;exfalso;apply Diff;reflexivity.
  - intro u. apply (extra_arrays _ _ _ _ Frame).
    + destruct f,g;try discriminate;exfalso;apply Diff;reflexivity.
    + destruct f,g;try discriminate;exfalso;apply Diff;reflexivity.
    + destruct f,g;try discriminate;exfalso;apply Diff;reflexivity.
    + destruct g;discriminate.
Qed.
Lemma decide (f g : Family) : {f = g} + {f <> g}.
Proof. decide equality. Qed.
Theorem update f k values s replies t :
  List.length values = argc (spec f) ->
  invoke P (exec P k) (root (spec f)) values s = Ok (replies,t) ->
  Live (heap s) -> Live (heap t).
Proof.
  intros Size Run Start g. destruct (decide f g) as [Eq|Different].
  - subst g. exact (own f _ _ _ _ _ Size Run (Start f)).
  - rewrite (AguaLPendingTempListPiTables.name f) in Run.
    pose proof (AguaLPendingWorkerInternerFrame.frame _ _ _ _ _ _ (legal f) Run) as Frame.
    exact (framed _ _ _ (distinct _ _ _ _ Different Frame) (Start g)).
Qed.
End AguaLPendingTempListPiUpdate.
Print Assumptions AguaLPendingTempListPiUpdate.own
  AguaLPendingTempListPiUpdate.distinct AguaLPendingTempListPiUpdate.update.
