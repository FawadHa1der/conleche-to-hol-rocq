(** A successful install_decl_step has a pin check, a fresh scratch
    scope and exactly one of two promotion arms. Index each remaining
    obligation by its actual preceding calls. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaCheckerSourceProgram
  AguaCheckerInstallDeclGuard AguaLInstallStepSuffix AguaLArenaLevelScratchInvariant
  AguaLPendingGraphState AguaLPendingGraphBefore AguaLPendingGraphPromote.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaLevelScratchInvariant
  AguaLPendingGraphState AguaLPendingGraphPromote.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphStep.

Local Opaque AguaCheckerSourceProgram exec invoke W U X64Words.eqb.

Definition Effects x fuel i v s :=
  forall k counts counted flushes flushed scratch opened results action,
    fuel = Datatypes.S k ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "tbl_cnt" [] (State (heap s) (localsInit [i;v])) = Ok (counts,counted) ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "flush_caches" [] (setLocs counted [2] counts) = Ok (flushes,flushed) ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "scratch_enter" [] (setLocs flushed [6] flushes) = Ok (scratch,opened) ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_step_go" [i;v] (setLocs opened [6] scratch) = Ok (results,action) ->
    Observed (cleared x true) (heap opened) ->
    LevelScratchInvariant (lg (cleared x true)) ->
    Grows x (cleared x true) ->
    Opened x (heap action) /\
    if X64Words.eqb (hd (W 0) (tl results)) (W 0)
    then Immediate x k v (hd (W 0) results) (hd (W 0) counts) (heap action)
    else Deferred x k i v (hd (W 0) results) (hd (W 0) counts)
      (hd (W 0) (tl (tl results))) (heap action).

Theorem action x fuel i v s values last :
  Observed x (heap s) -> Closed x -> Effects x fuel i v s ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_step" [i;v] s = Ok (values,last) ->
  Grown x (heap last).
Proof.
  intros Old Off Rule Call.
  destruct (AguaLInstallStepSuffix.execution _ _ _ _ _ _ Call)
    as (k & counts & counted & flushes & flushed & scratch & opened & results & acted &
        replies & done & Depth & Count & Flush & Scratch & Go & _ & _ & Final & Branch).
  pose proof (AguaLPendingGraphBefore.keep "tbl_cnt" _ _ _ _ _ x
    (or_introl eq_refl) Count Old) as Counted.
  pose proof (AguaLPendingGraphBefore.keep "flush_caches" _ _ _ _ _ x
    (or_intror eq_refl) Flush Counted) as Flushed.
  destruct (AguaLPendingGraphState.enter x k (setLocs flushed [6] flushes)
    _ _ Flushed Off Scratch) as (Entered & Inv & Grow).
  destruct (Rule _ _ _ _ _ _ _ _ _ Depth Count Flush Scratch Go Entered Inv Grow)
    as [Now Arm].
  rewrite Final. destruct Branch as [[Tag NoneCall]|[Tag SomeCall]]; rewrite Tag in Arm.
  - exact (AguaLPendingGraphPromote.immediate x (heap s) k v _ _
      (setLocs acted [3;4;5] results) _ _ Old Off Now Arm NoneCall).
  - exact (AguaLPendingGraphPromote.deferred x (heap s) k i v _ _ _
      (setLocs acted [3;4;5] results) _ _ Old Off Now Arm SomeCall).
Qed.

Definition Step x fuel i v s :=
  forall k guardStart checked middle actionStart,
    fuel = Datatypes.S k -> heap guardStart = heap s ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "and_pin_ok" [i] guardStart = Ok (checked,middle) ->
    hd (W 0) checked <> W 0 -> heap actionStart = heap middle ->
    AguaLPendingGraphBefore.Writes x k i (heap guardStart) /\
    forall y, Observed y (heap actionStart) -> Closed y -> Grows x y ->
      Effects y k i v actionStart.

Theorem declaration x fuel i v s values last :
  Observed x (heap s) -> Closed x -> Step x fuel i v s ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_decl_step" [i;v] s = Ok (values,last) ->
  Grown x (heap last).
Proof.
  intros Old Off Rule Call.
  destruct (checker_install_decl_guard _ _ _ _ _ _ Call)
    as (k & guardStart & checked & middle & actionStart & returned & done &
        Fuel & Start & Guard & Passed & Middle & Install & _ & Final & _).
  destruct (Rule _ _ _ _ _ Fuel Start Guard Passed Middle) as [Writes Body].
  rewrite <- Start in Old.
  destruct (AguaLPendingGraphBefore.guard _ _ _ _ _ _ Writes Guard Old Off)
    as (y & At & ClosedY & More).
  rewrite <- Middle in At.
  destruct (action y _ _ _ _ _ _ At ClosedY (Body y At ClosedY More) Install)
    as (z & End & ClosedZ & Next).
  rewrite Final. exists z.
  exact (conj End (conj ClosedZ (AguaLPendingGraphState.trans _ _ _ More Next))).
Qed.

End AguaLPendingGraphStep.
Print Assumptions AguaLPendingGraphStep.action AguaLPendingGraphStep.declaration.
