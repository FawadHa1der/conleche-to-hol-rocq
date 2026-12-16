(** Reduce intern_all_pins to the name and level store extensions
    and two incoming slice checks. All ten expression pushes and the
    level-list insertion preserve the observed graphs, with no caller
    obligation for any expression key, rehash, or metadata calculation. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLArenaHandle AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLPendingPinRecord AguaLPendingPinWrites AguaLPendingPinSimple
  AguaLPendingPinColumns AguaLPendingPinFvar AguaLPendingPinExpression
  AguaLPendingPinSlices AguaLPendingPinTargets AguaLPendingPinResources
  AguaLPendingPinLiteral AguaLPendingGraphPins
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLArenaHandle AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLPendingPinRecord AguaLPendingPinWrites AguaLPendingPinSimple
  AguaLPendingPinColumns AguaLPendingPinFvar AguaLPendingPinExpression
  AguaLPendingPinSlices AguaLPendingPinTargets AguaLPendingPinResources
  AguaLPendingPinLiteral AguaLPendingGraphPins.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinResidual.
Local Notation P := AguaCheckerSourceProgram.

Theorem writes c : Covered c -> Writes c.
Proof.
  intro Yes. destruct c; try (destruct Yes as [H|H]; discriminate).
  - exact lit_push.
  - exact app_push.
  - exact sort_push.
  - exact const_push.
  - exact letE_push.
  - exact bvar_push.
  - exact fvar_push.
  - exact lam_push.
  - exact forall_push.
  - exact proj_push.
  - exact ls_push.
Qed.

Local Opaque AguaCheckerSourceProgram invoke exec W U add.
Definition Need c y m tail t :=
  match constructorKind c with
  | NameKind | LevelKind => Bound c t /\ Target c y t
  | ExprKind => c = CLit -> Slice m tail
  | LevelsKind => Slice m tail
  end.

Definition Residual x fuel initial :=
  forall owner k outputs c args s tail replies t y,
    site fuel initial owner (Datatypes.S k) (Call outputs (procedure c) args) s ->
    evalArgs args s = Ok (W 0 :: tail) ->
    invoke P (exec P k) (procedure c) (W 0 :: tail) s = Ok (replies,t) ->
    Resources (heap s) -> Observed y (heap s) -> Closed y -> Grows x y ->
    Need c y (heap s) tail (heap t).

Theorem targets x fuel initial : Residual x fuel initial -> Targets x fuel initial.
Proof.
  intros Support owner k outputs c args s tail replies t y Path Args Run Live Obs Off Grow.
  pose proof (Support _ _ _ _ _ _ _ _ _ y Path Args Run Live Obs Off Grow) as Here.
  pose proof (AguaLPendingPinPushes.frame c _ _ _ _ _ Run) as F.
  destruct Live as [_ [_ [Lit Lists]]]. destruct Obs as [_ [Us Expr]].
  unfold Need in Here. destruct (constructorKind c) eqn:Kind.
  - pose proof (actual c _ _ _ _ _ (writes c (or_introl Kind)) Run) as Add.
    split.
    + destruct (cases c CLit) as [Same|Different].
      * subst c. exact (lit_bound _ _ _ F Add (Here eq_refl) Lit).
      * destruct c; first [exact I|discriminate|contradiction].
    + unfold Target. rewrite Kind. exact (expression _ _ _ _ _ F Add Expr).
  - exact Here.
  - exact Here.
  - assert (Same : c = CLevels) by (destruct c; first [reflexivity|discriminate]).
    subst c. pose proof (actual CLevels _ _ _ _ _ ls_push Run) as Add.
    split; [exact (ls_bound _ _ _ F Add Here Lists)|].
    exact (level_lists _ _ _ _ F Add Us).
Qed.

Theorem leaves x fuel initial : Residual x fuel initial -> Leaves x fuel initial.
Proof. intro Support. exact (AguaLPendingPinTargets.leaves _ _ _ (targets _ _ _ Support)). Qed.

Theorem intern x fuel first pv pinned :
  Observed x (heap first) -> Closed x -> Resources (heap first) ->
  Residual x fuel (heap first) ->
  invoke P (exec P fuel) "intern_all_pins" [] first = Ok (pv,pinned) ->
  Current x (heap pinned).
Proof.
  intros StateAt Off Live Support Run.
  exact (AguaLPendingGraphPins.intern _ _ _ _ _ StateAt Off Live (leaves _ _ _ Support) Run).
Qed.

End AguaLPendingPinResidual.
Print Assumptions AguaLPendingPinResidual.writes
  AguaLPendingPinResidual.targets
  AguaLPendingPinResidual.leaves
  AguaLPendingPinResidual.intern.
