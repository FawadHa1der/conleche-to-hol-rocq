(** The live EREC prefix survives both post-dispatch promotion arms,
    independently of any declaration semantics or successful decoding.
    A pending flag also suffices to preserve EREC across the dispatch. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLErecAllocMeaning AguaLErecInitializedPool AguaLErecProtection AguaLErecProtectionCalls
  AguaLEnvRec AguaLEnvRecReadback AguaLEnvInstallValue AguaLEnvPromoteVg AguaLEnvPromoteNew
  AguaLPendingDecode AguaLPendingPool AguaLPendingSome AguaLPendingSomeFrame
  AguaLInstallStepSuffix AguaLInstallDeferred AguaCheckerSourceProgram AguaCheckerSourcePart026.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLErecAllocMeaning AguaLErecInitializedPool AguaLErecProtection AguaLErecProtectionCalls
  AguaLEnvRec AguaLPendingDecode AguaLPendingSome AguaLPendingSomeFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingArms.

Lemma none_lookup :
  lookup AguaCheckerSourceProgram "is_none" = Some AguaCheckerSourceFn0861.
Proof. reflexivity. Qed.
Lemma flush_allowed : AguaLPendingPool.allowed "flush_caches" = true.
Proof. vm_compute; reflexivity. Qed.
Lemma reset_allowed : AguaLPendingPool.allowed "iw_reset" = true.
Proof. vm_compute; reflexivity. Qed.

Definition ready m v next nt :=
  let s := setLoc (State m (localsInit [v;next;nt])) 3 (W 0) in
  if U v <=? U next then setLoc s 3 (sub next v) else s.
Definition tail :=
  Seq (Call [4%nat] "tbl_grown" [Var 2])
  (Seq (Call [5%nat] "promote_new" [Var 3;Var 4;Var 1;Const (W 1)])
  (Seq (Call [5%nat] "scratch_drop" []) (Return [Const (W 0)]))).

Local Opaque AguaCheckerSourceProgram W U sub invoke.
Lemma entry p k m v next nt :
  step p k (body AguaCheckerSourceFn0861) (State m (localsInit [v;next;nt])) =
  step p k tail (ready m v next nt).
Proof.
  unfold ready.
  cbn [AguaCheckerSourceFn0861 body step bind evalC evalE evalCmp evalBin
    locals setLoc Nat.eqb localsInit nth].
  destruct (U v <=? U next); reflexivity.
Qed.

Lemma none_extension fuel v next nt s vs last :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "is_none" [v;next;nt] s = Ok (vs,last) ->
  ArrExt (erecP (heap s)) (erecP (heap last)).
Proof.
  intros Small Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ none_lookup Call)
    as (sig & t & Body & Values & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll, entry in Body.
  set (initial := ready (heap s) v next nt) in *.
  assert (Args : locals initial 2 = nt /\ locals initial 3 = growth v next /\
    locals initial 1 = next /\ heap initial = heap s).
  { unfold initial, ready, growth. destruct (U v <=? U next); repeat split; reflexivity. }
  destruct Args as (Two & Three & One & Start).
  cbn [tail step evalArgs evalE bind] in Body. rewrite Two in Body.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "tbl_grown" [nt] initial) as [[tables grown]|err] eqn:Table;
    cbn [step evalArgs evalE bind] in Body; [|discriminate].
  pose proof (@invoke_locals _ _ _ _ _ _ _ Table) as Same.
  set (copyStart := setLocs grown [4%nat] tables) in *.
  assert (Delta : locals copyStart 3 = growth v next).
  { change (locals grown 3 = growth v next). rewrite Same. exact Three. }
  assert (View : locals copyStart 1 = next).
  { change (locals grown 1 = next). rewrite Same. exact One. }
  assert (Tables : locals copyStart 4 = hd (W 0) tables) by reflexivity.
  rewrite Delta, Tables, View in Body.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "promote_new" [growth v next;hd (W 0) tables;next;W 1] copyStart)
    as [[copies copied]|err] eqn:Copy; cbn [step evalArgs evalE bind] in Body; [|discriminate].
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "scratch_drop" [] (setLocs copied [5%nat] copies))
    as [[drops dropped]|err] eqn:Drop; cbn [step evalArgs evalE bind] in Body; [|discriminate].
  injection Body as Signal StateEq. subst sig t vs last.
  assert (Size : PoolSmall (heap copyStart)).
  { change (PoolSmall (heap grown)).
    exact (call_pool _ _ _ _ _ _ _ Table ltac:(rewrite Start; exact Small)). }
  pose proof (AguaLEnvPromoteNew.promote_new _ _ _ _ _ _ _ _ Size Copy) as More.
  change (ArrExt (erecP (heap grown)) (erecP (heap copied))) in More.
  rewrite (table_pool _ _ _ _ _ Table), Start in More.
  pose proof (AguaLPendingPool.pool _ _ _ _ _ _ drop_allowed Drop) as Kept.
  change (erecP (heap dropped) = erecP (heap copied)) in Kept.
  change (ArrExt (erecP (heap s)) (erecP (heap dropped))). rewrite Kept. exact More.
Qed.

Local Opaque exec.

Lemma some_extension fuel i v next nt g s vs last :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "is_some" [i;v;next;nt;g] s = Ok (vs,last) ->
  ArrExt (erecP (heap s)) (erecP (heap last)).
Proof.
  intros Small Call.
  destruct (some_call _ _ _ _ _ _ _ _ _ Call) as
    [_ (k & before & ptrs & promoted & copyStart & tables & results & copied &
      _ & Bounds & Promote & Start & _ & _ & _ & Copy & Frame & Final & _)].
  destruct (Bounds Small) as [A B].
  pose proof (proj1 (AguaLEnvPromoteVg.invocation _ _ _ _ _ _ A Promote)) as Grow.
  pose proof (AguaLEnvPromoteNew.promote_new _ _ _ _ _ _ _ _ B Copy) as More.
  change (ArrExt (erecP (heap before)) (erecP (heap promoted))) in Grow.
  change (ArrExt (erecP (heap copyStart)) (erecP (heap copied))) in More.
  rewrite Start in Grow. rewrite Frame in More. rewrite Final.
  intros j w At. exact (More _ _ (Grow _ _ At)).
Qed.

Lemma table_count k args s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "tbl_cnt" args s = Ok (values,t) -> erecP (heap t) = erecP (heap s).
Proof.
  intro Call. destruct (protected_call tableCalls AguaCheckerSourceProgram k "tbl_cnt"
    args s values t (checked_closed _ _ table_safe) eq_refl Call) as [Words Top].
  unfold erecP, erecTop. rewrite Words, Top. reflexivity.
Qed.

Lemma pending_dispatch fuel i v s values t :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_step_go" [i;v] s = Ok (values,t) ->
  X64Words.eqb (hd (W 0) (tl values)) (W 0) = false ->
  ArrExt (erecP (heap s)) (erecP (heap t)).
Proof.
  intros Small Go Flag.
  destruct (AguaLInstallDeferred.installed _ _ _ _ _ _ Small Go Flag)
    as (k & rv & reset & tag & raw & ci & code & vk & start & next & group & called &
      _ & Reset & _ & _ & Tag & Size & Same & Run & _ & Final & _).
  destruct (AguaLEnvInstallValue.install _ _ _ _ _ _ _ _ _ Size
    (AguaLInstallDeferred.kind _ _ _ _ Tag) Run) as (_ & _ & _ & Grow & _).
  change (ArrExt (erecP (heap start)) (erecP (heap called))) in Grow.
  rewrite Same, (AguaLPendingPool.pool _ _ _ _ _ _ reset_allowed Reset) in Grow.
  rewrite Final. exact Grow.
Qed.

Theorem through_step fuel i v s vs last :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_step" [i;v] s = Ok (vs,last) ->
  exists k dispatch results action,
    fuel = Datatypes.S k /\ PoolSmall (heap dispatch) /\
    erecP (heap dispatch) = erecP (heap s) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_step_go" [i;v] dispatch = Ok (results,action) /\
    vs = [hd (W 0) results] /\
    ArrExt (erecP (heap action)) (erecP (heap last)) /\
    (X64Words.eqb (hd (W 0) (tl results)) (W 0) = false ->
      ArrExt (erecP (heap s)) (erecP (heap last))).
Proof.
  intros Small Call.
  destruct (AguaLInstallStepSuffix.execution _ _ _ _ _ _ Call)
    as (k & counts & counted & flushes & flushed & scratch & opened & results &
        action & replies & done & Fuel & Count & Flush & Scratch & Go & _ & Values & Final & Branch).
  pose proof (call_pool _ _ _ _ _ _ _ Count Small) as A.
  pose proof (call_pool _ _ _ _ _ _ _ Flush A) as B.
  pose proof (call_pool _ _ _ _ _ _ _ Scratch B) as C.
  pose proof (call_pool _ _ _ _ _ _ _ Go C) as D.
  assert (Start : erecP (heap opened) = erecP (heap s)).
  { pose proof (AguaLPendingPool.pool _ _ _ _ _ _ AguaLPendingPool.enter Scratch) as M.
    pose proof (AguaLPendingPool.pool _ _ _ _ _ _ flush_allowed Flush) as N.
    pose proof (table_count _ _ _ _ _ Count) as O.
    cbn [setLocs setLoc heap] in M,N,O. rewrite M,N. exact O. }
  assert (Extension : ArrExt (erecP (heap action)) (erecP (heap last))).
  { rewrite Final. destruct Branch as [[_ NoneCall]|[_ SomeCall]].
    - exact (none_extension _ _ _ _ (setLocs action [3%nat;4%nat;5%nat] results) _ _ D NoneCall).
    - exact (some_extension _ _ _ _ _ _ (setLocs action [3%nat;4%nat;5%nat] results) _ _ D SomeCall). }
  exists k,(setLocs opened [6%nat] scratch),results,action.
  split; [exact Fuel|]. split; [exact C|]. split; [exact Start|].
  split; [exact Go|]. split; [exact Values|]. split; [exact Extension|].
  intro Flag. pose proof (pending_dispatch _ _ _ (setLocs opened [6%nat] scratch) _ _ C Go Flag) as Grow.
  rewrite <- Start. intros j w At. exact (Extension _ _ (Grow _ _ At)).
Qed.
End AguaLPendingArms.
Print Assumptions
  AguaLPendingArms.none_extension
  AguaLPendingArms.some_extension
  AguaLPendingArms.pending_dispatch
  AguaLPendingArms.through_step.
