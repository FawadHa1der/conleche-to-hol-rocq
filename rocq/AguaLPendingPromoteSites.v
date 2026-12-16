(** The ROM guard and immediate branches use the existing fold. Under
    successful promote_new and promote_vg calls the remaining work is
    the pre-copy footprint for names and the reached non-name wrappers.
    All dispatch, memo-table and name-bracket effects are derived. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaLevelScratchInvariant
  AguaLInstallFoldOrdered AguaLPendingSome AguaLPendingArms AguaLPendingGraphState
  AguaLPendingGraphPromote AguaLPendingGraphDispatch AguaLPendingGraphReductions
  AguaLPendingGraphFold AguaLPendingRomFold AguaLPendingPinResources
  AguaLArenaPool AguaLFrontStrPutPool AguaLPendingPromoteSize
  AguaLPendingLqPath AguaLPendingPromoteArms AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaLevelScratchInvariant
  AguaLInstallFoldOrdered AguaLPendingSome AguaLPendingArms AguaLPendingGraphState
  AguaLPendingGraphPromote AguaLPendingPinResources AguaLPendingLqPath AguaLArenaPool.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingPromoteSites.
Module D := AguaLPendingGraphDispatch.
Module R := AguaLPendingGraphReductions.
Module B := AguaLPendingRomFold.
Module A := AguaLPendingPromoteArms.
Module Q := AguaLPendingPromoteSize.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram exec invoke W U X64Words.eqb.

Definition Arms x k name args s :=
  forall replies t, Opened x (heap s) ->
    invoke P (exec P k) name args s = Ok (replies,t) ->
    forall a owner j outputs es u vs answers last,
      Reach name k args (heap s) owner (Datatypes.S j) (Call outputs (A.root a) es) u ->
      evalArgs es u = Ok vs ->
      invoke P (exec P j) (A.root a) vs u = Ok (answers,last) ->
      Opened x (heap u) ->
      A.Required x a j vs (heap u).

Theorem arms x k name args s : PoolSmall (heap s) -> Arms x k name args s -> R.Arms x k name args s.
Proof.
  intros Small Rules replies t Start Outer owner j outputs f es u vs answers last Kind Path Eval Run Before.
  change (existsb (String.eqb f) ["pn_arm";"pl_arm";"pe_arm"] = true) in Kind.
  apply existsb_exists in Kind as (g & Member & Equal). apply String.eqb_eq in Equal. subst g.
  assert (Use : forall a, f = A.root a -> Opened x (heap last)).
  { intros a Eq. subst f.
    exact (A.executed x a j vs u answers last
      (Q.reached _ _ _ _ _ _ _ _ Path Small)
      (Rules replies t Start Outer a owner j outputs es u vs answers last Path Eval Run Before)
      Run Before). }
  destruct Member as [E|[E|[E|[]]]].
  - apply (Use A.Names). symmetry. exact E.
  - apply (Use A.Levels). symmetry. exact E.
  - apply (Use A.Expressions). symmetry. exact E.
Qed.

Definition Now x fuel v next nt m :=
  forall k tables grown,
    fuel = Datatypes.S k ->
    invoke P (exec P k) "tbl_grown" [nt]
      (ready m v next nt) = Ok (tables,grown) ->
    Arms x k "promote_new" [growth v next;hd (W 0) tables;next;W 1]
      (setLocs grown [4%nat] tables).

Definition Later x fuel i v next nt g m :=
  forall k tables grown,
    fuel = Datatypes.S k ->
    invoke P (exec P k)
      "tbl_grown" [nt] (afterGrowth m i v next nt g) = Ok (tables,grown) ->
    Arms x k "promote_vg" [g;next] (setLocs grown [6%nat] tables) /\
    forall pointers promoted pushed,
      invoke P (exec P k)
        "promote_vg" [g;next] (setLocs grown [6%nat] tables) = Ok (pointers,promoted) ->
      invoke P (exec P k)
        "pend_push" [hd (W 0) pointers;i;v] (setLocs promoted [8%nat] pointers) = Ok ([W 0],pushed) ->
      Arms x k "promote_new" [growth v next;hd (W 0) tables;next;W 0]
        (setLocs pushed [7%nat] [W 0]).

Definition Sites x fuel i v s :=
  forall k counts counted flushes flushed scratch opened results action,
    fuel = Datatypes.S k ->
    invoke P (exec P k)
      "tbl_cnt" [] (State (heap s) (localsInit [i;v])) = Ok (counts,counted) ->
    invoke P (exec P k)
      "flush_caches" [] (setLocs counted [2] counts) = Ok (flushes,flushed) ->
    invoke P (exec P k)
      "scratch_enter" [] (setLocs flushed [6] flushes) = Ok (scratch,opened) ->
    invoke P (exec P k)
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

Theorem sites x fuel i v s : PoolSmall (heap s) -> Sites x fuel i v s -> R.Sites x fuel i v s.
Proof.
  intros Small Rules k counts counted flushes flushed scratch opened results action
    Depth Count Flush Scratch Go Entered Inv Grow.
  destruct (Rules _ _ _ _ _ _ _ _ _ Depth Count Flush Scratch Go Entered Inv Grow)
    as [Dispatch Next].
  split; [exact Dispatch|]. intro Done. specialize (Next Done).
  pose proof (Q.call _ _ _ _ _ _ Count Small) as Size1.
  pose proof (Q.call _ _ _ _ _ _ Flush Size1) as Size2.
  pose proof (Q.call _ _ _ _ _ _ Scratch Size2) as Size3.
  pose proof (Q.call _ _ _ _ _ _ Go Size3) as Size4.
  destruct (X64Words.eqb (hd (W 0) (tl results)) (W 0)).
  - intros n tables grown Level Table. apply arms; [|exact (Next n tables grown Level Table)].
    change (PoolSmall (heap grown)). apply (Q.call _ _ _ _ _ _ Table).
    unfold ready. destruct (Z.leb (U v) (U (hd (W 0) results))); exact Size4.
  - intros n tables grown Level Table. destruct (Next n tables grown Level Table) as [First More].
    assert (Size5 : PoolSmall (heap grown)).
    { apply (Q.call _ _ _ _ _ _ Table).
      unfold afterGrowth. destruct (Z.leb (U v) (U (hd (W 0) results))); exact Size4. }
    split; [exact (arms _ _ _ _ (setLocs grown [6%nat] tables) Size5 First)|].
    intros pointers promoted pushed Copy Push. apply arms.
    + exact (Q.call _ _ _ _ _ _ Push (Q.call _ _ _ _ _ _ Copy Size5)).
    + exact (More pointers promoted pushed Copy Push).
Qed.

Definition Required x lo hi acc initial :=
  forall i v fuel start values next,
    lo <= i < hi ->
    Ordered P "install_decl_step" lo i acc initial v (heap start) ->
    invoke P (exec P fuel) "install_decl_step" [W (Z.of_nat i);v] start = Ok (values,next) ->
    forall y, Observed y (heap start) -> Closed y -> Grows x y ->
      forall k guardStart checked middle actionStart,
        fuel = Datatypes.S k -> heap guardStart = heap start ->
        invoke P (exec P k) "and_pin_ok" [W (Z.of_nat i)] guardStart = Ok (checked,middle) ->
        hd (W 0) checked <> W 0 -> heap actionStart = heap middle ->
        (lo < i -> B.GuardPool k (W (Z.of_nat i)) (heap guardStart)) /\
        forall z, Observed z (heap actionStart) -> Closed z -> Grows y z ->
          Sites z k (W (Z.of_nat i)) v actionStart.

Theorem required x lo hi acc initial :
  PoolSmall initial -> Required x lo hi acc initial -> B.Required x lo hi acc initial.
Proof.
  intros Small Rules i v fuel start values next Range Prefix Call y Seen Shut More
    k guardStart checked middle actionStart Depth First Guard Passed Init.
  destruct (Rules _ _ _ _ _ _ Range Prefix Call y Seen Shut More
    _ _ _ _ _ Depth First Guard Passed Init) as [Pool Body].
  split; [exact Pool|]. intros z Obs Off Grow.
  apply sites; [|exact (Body z Obs Off Grow)].
  rewrite Init. apply (Q.call _ _ _ _ _ _ Guard). rewrite First.
  exact (Q.ordered _ _ _ _ _ _ _ Prefix Small).
Qed.

Theorem install lo hi acc m result final :
  Ordered P "install_decl_step" lo hi acc m result final ->
  forall x, Observed x m -> Closed x -> Resources m -> Required x lo hi acc m -> Grown x final.
Proof.
  intros Calls x Before Off Live Work.
  exact (B.install _ _ _ _ _ _ Calls x Before Off Live (required _ _ _ _ _ (AguaLFrontStrPutPool.pool_ok_small _ (proj1 Live)) Work)).
Qed.

End AguaLPendingPromoteSites.
