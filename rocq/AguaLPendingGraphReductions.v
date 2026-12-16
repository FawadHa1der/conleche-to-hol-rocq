(** Fold the reduced obligations back into the original installation proof.
    The ROM case leaves the three ROM decoders. Immediate dispatch leaves
    only the selected declaration check. Both promotions leave only calls
    to the three arm decoders. The deferred install itself, and the whole
    canonical comparison, require no graph effect hypothesis. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaLevelScratchInvariant
  AguaLInstallFoldOrdered AguaLPendingSome AguaLPendingArms AguaLPendingGraphState
  AguaLPendingGraphPromote AguaLPendingGraphDispatch AguaLPendingGraphStep
  AguaLPendingGraphFold AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaLevelScratchInvariant
  AguaLInstallFoldOrdered AguaLPendingSome AguaLPendingArms AguaLPendingGraphState
  AguaLPendingGraphPromote.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphReductions.
Module D := AguaLPendingGraphDispatch.
Local Opaque AguaCheckerSourceProgram exec invoke W U X64Words.eqb.

Definition Arms x k name args s :=
  forall replies t, Opened x (heap s) ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) name args s = Ok (replies,t) ->
    D.SiteCalls D.promote (Opened x) name k args s.

Definition Now x fuel v next nt m :=
  forall k tables grown,
    fuel = Datatypes.S k ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) "tbl_grown" [nt]
      (ready m v next nt) = Ok (tables,grown) ->
    Arms x k "promote_new" [growth v next;hd (W 0) tables;next;W 1]
      (setLocs grown [4%nat] tables).

Lemma immediate_promotes x fuel v next nt m :
  Now x fuel v next nt m -> Immediate x fuel v next nt m.
Proof.
  intros Sites k tables grown Depth Call.
  exact (D.promote_call x k "promote_new" _ _ eq_refl (Sites k tables grown Depth Call)).
Qed.

Definition Later x fuel i v next nt g m :=
  forall k tables grown,
    fuel = Datatypes.S k ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "tbl_grown" [nt] (afterGrowth m i v next nt g) = Ok (tables,grown) ->
    Arms x k "promote_vg" [g;next] (setLocs grown [6%nat] tables) /\
    forall pointers promoted pushed,
      invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
        "promote_vg" [g;next] (setLocs grown [6%nat] tables) = Ok (pointers,promoted) ->
      invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
        "pend_push" [hd (W 0) pointers;i;v] (setLocs promoted [8%nat] pointers) = Ok ([W 0],pushed) ->
      Arms x k "promote_new" [growth v next;hd (W 0) tables;next;W 0]
        (setLocs pushed [7%nat] [W 0]).

Lemma deferred_promotes x fuel i v next nt g m :
  Later x fuel i v next nt g m -> Deferred x fuel i v next nt g m.
Proof.
  intros Sites k tables grown Depth Call.
  destruct (Sites k tables grown Depth Call) as [First Next].
  split; [exact (D.promote_call x k "promote_vg" _ _ eq_refl First)|].
  intros pointers promoted pushed Copy Push.
  exact (D.promote_call x k "promote_new" _ _ eq_refl (Next pointers promoted pushed Copy Push)).
Qed.

Definition Sites x fuel i v s :=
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
    D.ImmediateCalls x k i v (setLocs opened [6] scratch) results action /\
    (Opened x (heap action) ->
    if X64Words.eqb (hd (W 0) (tl results)) (W 0)
    then Now x k v (hd (W 0) results) (hd (W 0) counts) (heap action)
    else Later x k i v (hd (W 0) results) (hd (W 0) counts)
      (hd (W 0) (tl (tl results))) (heap action)).

Lemma effects x fuel i v s :
  Sites x fuel i v s -> AguaLPendingGraphStep.Effects x fuel i v s.
Proof.
  intros Needed k counts counted flushes flushed scratch opened results action
    Depth Count Flush Scratch Go Entered Inv Grow.
  destruct (Needed _ _ _ _ _ _ _ _ _ Depth Count Flush Scratch Go Entered Inv Grow)
    as [ImmediateCase Next].
  assert (Start : Opened x (heap (setLocs opened [6] scratch))).
  { exists (cleared x true). exact (conj Entered (conj (proj2 Inv) Grow)). }
  pose proof (D.dispatch _ _ _ _ _ _ _ Start ImmediateCase Go) as Done.
  split; [exact Done|]. specialize (Next Done).
  destruct (X64Words.eqb (hd (W 0) (tl results)) (W 0)); [apply immediate_promotes|apply deferred_promotes]; exact Next.
Qed.

Definition RequiredStep x fuel i v s :=
  forall k guardStart checked middle actionStart,
    fuel = Datatypes.S k -> heap guardStart = heap s ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "and_pin_ok" [i] guardStart = Ok (checked,middle) ->
    hd (W 0) checked <> W 0 -> heap actionStart = heap middle ->
    D.NamedCalls x k i (heap guardStart) /\
    forall y, Observed y (heap actionStart) -> Closed y -> Grows x y ->
      Sites y k i v actionStart.

Lemma step x fuel i v s :
  RequiredStep x fuel i v s -> AguaLPendingGraphStep.Step x fuel i v s.
Proof.
  intros H k guardStart checked middle actionStart Depth First Guard Passed Init.
  destruct (H _ _ _ _ _ Depth First Guard Passed Init) as [GuardWork Body].
  split; [exact (D.writes _ _ _ _ GuardWork)|].
  intros y Obs Off Grow. exact (effects _ _ _ _ _ (Body y Obs Off Grow)).
Qed.

Definition Required x lo hi acc initial :=
  forall i v fuel start values next,
    lo <= i < hi ->
    Ordered AguaCheckerSourceProgram "install_decl_step" lo i acc initial v (heap start) ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "install_decl_step" [W (Z.of_nat i);v] start = Ok (values,next) ->
    forall y, Observed y (heap start) -> Closed y -> Grows x y ->
      RequiredStep y fuel (W (Z.of_nat i)) v start.

Theorem steps x lo hi acc initial :
  Required x lo hi acc initial -> AguaLPendingGraphFold.Steps x lo hi acc initial.
Proof.
  intros H i v fuel start values next Range Prefix Call y Seen Shut More.
  exact (step _ _ _ _ _ (H _ _ _ _ _ _ Range Prefix Call y Seen Shut More)).
Qed.

Theorem install lo hi acc m result final :
  Ordered AguaCheckerSourceProgram "install_decl_step" lo hi acc m result final ->
  forall x, Observed x m -> Closed x -> Required x lo hi acc m -> Grown x final.
Proof.
  intros Calls x Old Off Work.
  exact (AguaLPendingGraphFold.install _ _ _ _ _ _ Calls x Old Off (steps _ _ _ _ _ Work)).
Qed.

End AguaLPendingGraphReductions.
Print Assumptions AguaLPendingGraphReductions.effects AguaLPendingGraphReductions.step
  AguaLPendingGraphReductions.steps AguaLPendingGraphReductions.install.
