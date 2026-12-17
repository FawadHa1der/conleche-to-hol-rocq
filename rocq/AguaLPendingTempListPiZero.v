(** Only the flag-cleared branch is needed. A successful probe
    returns an actual bounded row. A successful miss uses the
    nullary store rule and returns the first index. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe
  AguaLArenaProbe AguaLArenaProbeIndexBounds AguaLArenaNullaryFind AguaLArenaNullaryAppend
  AguaLArenaFindCode AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaNullaryInternControl AguaLArenaNullaryInternFind AguaLArenaNullaryInternPush
  AguaLPendingLevelZero AguaLPendingTempParamBounds AguaLPendingTempHandles AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe
  AguaLArenaProbe AguaLArenaProbeIndexBounds AguaLArenaNullaryFind AguaLArenaNullaryAppend
  AguaLArenaFindCode AguaLArenaFindReady AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaNullaryInternControl AguaLArenaNullaryInternFind AguaLArenaNullaryInternPush
  AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiZero.
Local Notation P := AguaCheckerSourceProgram.
Module D := AguaLPendingLevelZero.
Lemma limit : U (W 0) <= 2415919104.
Proof. change (0 <= 2415919104). lia. Qed.
Local Opaque AguaCheckerSourceProgram U W probe.
Definition Closed m := exists p q, NullaryStore unit word LevelKind (constructorSchema CZero) m false p q.
Lemma body_low p fuel findName pushName growth s persistent scratch r final :
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap s) false persistent scratch ->
  lookup p findName=Some (exactNullaryFind 9) ->
  lookup p pushName=Some (exactNullaryPush 8 9 (W 8) growth) ->
  step p (exec p fuel) (nullaryInternBody findName pushName) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ Low value.
Proof.
  intros Rel FindLookup PushLookup Run.
  pose proof Rel as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold nullaryInternBody in Run; cbn [step evalE bind] in Run.
  set (start:=setLoc s 0 nullaryHash) in *.
  destruct (step p (exec p fuel) (nullaryFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (nullary_find_call unit word LevelKind (constructorSchema CZero) tt p fuel findName (W 0)
    start persistent signal mid ltac:(intros [];reflexivity) eq_refl FindLookup Persistent Layout0 Call)
    as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]];
    rewrite Values in Run,Probe.
  - assert (Hit : storeProbe (constructorSchema CZero) (heap s) (W 0) (fun _=>true)
      true (W 0) nullaryHash = [W 1;i;j;d]).
    { unfold storeProbe. unfold nullaryProbe in Probe. symmetry. exact Probe. }
    pose proof (proj2 (store_probe_hit_index_bounds unit word LevelKind (constructorSchema CZero)
      (fun _ _=>true) (fun _ _ _ _=>True) (fun _ _ _=>nullaryHash) (fun _ _ _ key=>key=W 0)
      (heap s) (W 0) persistent (fun _=>true) true (W 0) nullaryHash i j d Persistent Layout0 Hit))
      as Bound.
    rewrite nullary_hit_one in Run by reflexivity. cbn [bind] in Run.
    injection Run as Signal Output. subst r final.
    exists (add (W 0) i). split;[reflexivity|].
    apply AguaLPendingTempParamBounds.fits.
    + exact limit.
    + apply Z.lt_le_incl. exact Bound.
  - rewrite nullary_hit_zero in Run by reflexivity. cbn [bind step] in Run.
    set (ready:=setLocs start [2%nat;3%nat;4%nat;5%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC nullaryOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=false) by (apply nullary_open_read with (s:=ready); assumption).
    subst opened. cbn [step bind] in Run.
    destruct (step p (exec p fuel) (nullaryPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Push;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:storeProbe (constructorSchema CZero) (heap ready) (W 0) (fun _=>true) true (W 0) nullaryHash=
      [W 0;W 0;locals ready 4;d]).
    { unfold storeProbe; unfold nullaryProbe in Probe; symmetry; exact Probe. }
    destruct (nullary_push_call_persistent unit word LevelKind (constructorSchema CZero) tt p fuel
      pushName growth ready persistent scratch d signal after (W 0)
      ltac:(intros [];reflexivity) (constructor_schema_wf CZero) eq_refl Rel MissProbe PushLookup Push)
      as [Signal [Index Updated]].
    subst signal. rewrite nullary_return in Run. rewrite Index,add_zero in Run.
    injection Run as Signal Output. subst r final. exists (W 0). split;[reflexivity|exact AguaLPendingTempHandles.zero].
Qed.
Theorem low k s vs t :
  Closed (heap s) ->
  invoke P (exec P k) "intern_zero" [] s = Ok (vs,t) -> Low (hd (W 0) vs).
Proof.
  intros (p & q & Store) Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ D.intern_code Run) as (r & last & Body & Returns & _).
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|]. rewrite exec_unroll in Body.
  destruct (body_low P k "zero_find" "zero_push" _ (State (heap s) (localsInit []))
    p q r last Store D.find_code D.push_code Body) as (v & Eq & Width).
  subst r vs. exact Width.
Qed.
End AguaLPendingTempListPiZero.
Print Assumptions AguaLPendingTempListPiZero.low.
