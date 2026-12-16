(** From intern_all_pins through all successful insertions. The only
    remaining site obligations are the three name and five level graph
    updates. Every slice bound has been discharged from its actual caller. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinReach AguaLPendingPinLiteral AguaLPendingPinResources
  AguaLPendingPinRecord AguaLPendingPinPushes AguaLPendingPinFootprint AguaLPendingPinSlices
  AguaLPendingPinTargets AguaLPendingPinResidual AguaLArenaHandle
  AguaLArenaNamePoolBounded AguaLArenaStringPushPrefix AguaLPendingSlicePush
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinReach AguaLPendingPinLiteral AguaLPendingPinResources
  AguaLPendingPinRecord AguaLPendingPinPushes AguaLPendingPinFootprint AguaLPendingPinSlices
  AguaLPendingPinTargets AguaLPendingPinResidual AguaLArenaHandle
  AguaLArenaNamePoolBounded AguaLArenaStringPushPrefix AguaLPendingSlicePush.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinNamesLevels.
Local Notation P := AguaCheckerSourceProgram.

Lemma tail_safe : suffix CStr tailN = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke.
Definition string_fields tail :=
  [nth 0 tail (W 0);nth 1 tail (W 0);nth 2 tail (W 0);nth 3 tail (W 0)].
Lemma str_record k tail s vs t :
  invoke P (exec P k) "nstr_push" (W 0 :: tail) s = Ok (vs,t) ->
  Added CStr (heap s) (heap t) (string_fields tail).
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ codeN Run) as (r & last & Body & _ & End).
  subst t. destruct k as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body.
  destruct (string_push_prefix P (exec P k) tailN (State (heap s) (localsInit (W 0 :: tail)))
    r last Body) as (mid & Mem & _ & _ & Room & Tail).
  exact (AguaLPendingPinRecord.append CStr k tailN mid r last (heap s)
    (string_fields tail) _ _ Mem Room eq_refl tail_safe Tail).
Qed.
Lemma str_bound k tail s vs t :
  invoke P (exec P k) "nstr_push" (W 0 :: tail) s = Ok (vs,t) ->
  Slice (heap s) (tl tail) -> NamePoolBounded (heap s) -> NamePoolBounded (heap t).
Proof.
  intros Run Fit. pose proof (AguaLPendingPinPushes.frame CStr _ _ _ _ _ Run) as F.
  pose proof (str_record _ _ _ _ _ Run) as Add.
  refine (step_bound CStr _ _ _ (W 1) (W 2) F Add eq_refl eq_refl _).
  destruct tail; exact Fit.
Qed.

Definition NamesLevels x fuel initial :=
  forall owner k outputs c args s tail replies t y,
    constructorKind c = NameKind \/ constructorKind c = LevelKind ->
    site fuel initial owner (Datatypes.S k) (Call outputs (procedure c) args) s ->
    evalArgs args s = Ok (W 0 :: tail) ->
    invoke P (exec P k) (procedure c) (W 0 :: tail) s = Ok (replies,t) ->
    Resources (heap s) -> Observed y (heap s) -> Closed y -> Grows x y ->
    Target c y (heap t).

Theorem residual x fuel initial :
  NamesLevels x fuel initial -> Residual x fuel initial.
Proof.
  intros Support owner k outputs c args s tail replies t y Path Args Run Live Obs Off Grow.
  unfold Need. destruct (constructorKind c) eqn:Kind.
  - intro E. subst c. exact (lit_push_bound _ _ _ _ _ _ _ _ Path Args Live).
  - split.
    + destruct (cases c CStr) as [Same|Different].
      * subst c. exact (str_bound _ _ _ _ _ Run
          (nstr_push_bound _ _ _ _ _ _ _ _ Path Args Live) (proj1 (proj2 Live))).
      * destruct c; first [exact I|discriminate|contradiction].
    + exact (Support _ _ _ c _ _ _ _ _ y (or_introl Kind) Path Args Run Live Obs Off Grow).
  - split.
    + destruct c; first [exact I|discriminate].
    + exact (Support _ _ _ c _ _ _ _ _ y (or_intror Kind) Path Args Run Live Obs Off Grow).
  - assert (Same : c = CLevels) by (destruct c; first [reflexivity|discriminate]).
    subst c. exact (ls_push_bound _ _ _ _ _ _ _ _ Path Args Live).
Qed.

Theorem intern x fuel first pv pinned :
  Observed x (heap first) -> Closed x -> Resources (heap first) ->
  NamesLevels x fuel (heap first) ->
  invoke P (exec P fuel) "intern_all_pins" [] first = Ok (pv,pinned) ->
  Current x (heap pinned).
Proof.
  intros StateAt Off Live Support Run.
  exact (AguaLPendingPinResidual.intern _ _ _ _ _ StateAt Off Live
    (residual _ _ _ Support) Run).
Qed.

End AguaLPendingPinNamesLevels.
Print Assumptions AguaLPendingPinNamesLevels.tail_safe
  AguaLPendingPinNamesLevels.str_record
  AguaLPendingPinNamesLevels.str_bound
  AguaLPendingPinNamesLevels.residual
  AguaLPendingPinNamesLevels.intern.
