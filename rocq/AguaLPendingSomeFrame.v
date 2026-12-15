(** Through the two promotions, separate the concrete PEND and CTL frames
    from the EREC extension and value-group denotation still required. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLProtectedControlCell AguaLErecProtection AguaLErecProtectionCalls
  AguaLEnvRec AguaLPendingPush AguaLPendingMarker AguaLPendingDecode
  AguaLPendingPool AguaLPendingReads AguaLPendingAppend AguaLPendingAppendCall
  AguaLPendingSome AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLProtectedControlCell AguaLErecProtection AguaLErecProtectionCalls
  AguaLEnvRec AguaLPendingDecode AguaLPendingReads AguaLPendingAppend AguaLPendingSome.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSomeFrame.

(** The control-array copy in check_b is outside the installation branch. *)
Definition unchanged name :=
  AguaLPendingReads.allowed name && negb (String.eqb name "check_b").
Lemma control_safe :
  controlProgramSafeb (W 130) unchanged AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Definition tableCalls name := String.eqb name "tbl_grown" || String.eqb name "tbl_cnt".
Lemma table_safe : programCheck tableCalls AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Lemma drop_allowed : AguaLPendingPool.allowed "scratch_drop" = true.
Proof. vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke U W readWord decVG.

Lemma unchanged_call name k args s values t :
  unchanged name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (values,t) ->
  pendCount (heap t) = pendCount (heap s) /\ records (heap t) = records (heap s).
Proof.
  intros Allowed Call. split.
  - pose proof (call_control_preserved (W 130) unchanged AguaCheckerSourceProgram
      k name args s values t (control_program_closed _ _ _ control_safe) Allowed Call) as Cell.
    unfold ControlPreserved in Cell. unfold pendCount. rewrite Cell. reflexivity.
  - apply andb_true_iff in Allowed as [Array _]. exact (preserves _ _ _ _ _ _ Array Call).
Qed.

Lemma table_pool k args s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "tbl_grown" args s = Ok (values,t) -> erecP (heap t) = erecP (heap s).
Proof.
  intro Call. destruct (protected_call tableCalls AguaCheckerSourceProgram k "tbl_grown"
    args s values t (checked_closed _ _ table_safe) eq_refl Call) as [Words Top].
  unfold erecP, erecTop. rewrite Words, Top. reflexivity.
Qed.

Lemma pushed_count k g i v s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "pend_push" [g;i;v] s = Ok (values,t) ->
  pendCount (heap t) = Datatypes.S (pendCount (heap s)).
Proof.
  intro Call.
  destruct (@invoke_body AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "pend_push" AguaLPendingPush.pushFunction [g;i;v] s values t
    AguaLPendingMarker.source_push Call) as (sig & last & Body & _ & Final).
  destruct (AguaLPendingAppendCall.execution _ _ _ _ _ _ _ _ Body)
    as (_ & Heap & Guard & _ & Control).
  subst t. cbn [heap]. rewrite Heap. apply next_count; assumption.
Qed.

(** The returned pointer is allowed to differ from g. Growth of the
    pool alone cannot decode a newly allocated record at that pointer. *)
Definition Appended fuel initial final i v next g :=
  pendCount final = Datatypes.S (pendCount initial) /\
  exists k before pointers promoted copyStart tables results copied,
    fuel = Datatypes.S k /\
    (PoolSmall initial -> PoolSmall (heap before) /\ PoolSmall (heap copyStart)) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "promote_vg" [g;next] before = Ok (pointers,promoted) /\
    erecP (heap before) = erecP initial /\
    pendCount (heap promoted) = pendCount initial /\
    records (heap promoted) = records initial /\
    records final = records (pendPushMem (heap promoted) (hd (W 0) pointers) i v) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "promote_new" [growth v next;hd (W 0) tables;next;W 0] copyStart = Ok (results,copied) /\
    erecP (heap copyStart) = erecP (heap promoted) /\
    erecP final = erecP (heap copied) /\
    forall pend group,
      PendR initial pend ->
      ArrExt (erecP (heap before)) (erecP (heap promoted)) ->
      decVG (erecP (heap promoted)) (Z.to_nat (U (hd (W 0) pointers))) = Some group ->
      ArrExt (erecP (heap copyStart)) (erecP (heap copied)) ->
      PendR final (pend ++ [Pending group (Z.to_nat (U i)) (Z.to_nat (U v))])%list.

Theorem append_trace fuel i v next nt g m final :
  Trace fuel i v next nt g m final -> Appended fuel m final i v next g.
Proof.
  intros (k & tables & grown & pointers & promoted & pushed & copiedValues & copied &
          droppedValues & dropped & Fuel & Table & Promote & Push & Memory & Copy & Drop & Final).
  subst final.
  assert (Start : heap (afterGrowth m i v next nt g) = m).
  { unfold afterGrowth. destruct (U v <=? U next); reflexivity. }
  destruct (unchanged_call "tbl_grown" _ _ _ _ _ eq_refl Table) as [C0 A0].
  destruct (unchanged_call "promote_vg" _ _ _ _ _ eq_refl Promote) as [C1 A1].
  destruct (unchanged_call "promote_new" _ _ _ _ _ eq_refl Copy) as [C2 A2].
  destruct (unchanged_call "scratch_drop" _ _ _ _ _ eq_refl Drop) as [C3 A3].
  rewrite Start in C0, A0.
  cbn [setLocs setLoc heap] in C1, A1, C2, A2, C3, A3.
  rewrite C0 in C1. rewrite A0 in A1. rewrite C2 in C3. rewrite A2 in A3.
  pose proof (pushed_count _ _ _ _ _ _ _ Push) as Next.
  cbn [setLocs setLoc heap] in Next.
  split; [rewrite C3, Next, C1; reflexivity|].
  assert (TablePool : erecP (heap grown) = erecP m).
  { rewrite (table_pool _ _ _ _ _ Table), Start. reflexivity. }
  pose proof (AguaLPendingPool.pool _ _ _ _ _ _ drop_allowed Drop) as DropPool.
  cbn [setLocs setLoc heap] in DropPool.
  exists k, (setLocs grown [6%nat] tables), pointers, promoted,
    (setLocs pushed [7%nat] [W 0]),
    tables, copiedValues, copied.
  split; [exact Fuel|]. split.
  { intro Small.
    assert (First : PoolSmall (heap grown)).
    { eapply call_pool; [exact Table|]. rewrite Start. exact Small. }
    split; [exact First|].
    change (PoolSmall (heap pushed)).
    eapply call_pool; [exact Push|].
    change (PoolSmall (heap promoted)).
    eapply call_pool; [exact Promote|exact First]. }
  split; [exact Promote|].
  split; [exact TablePool|].
  split; [exact C1|]. split; [exact A1|].
  split; [rewrite A3, Memory; reflexivity|].
  split; [exact Copy|].
  split; [change (erecP (heap pushed) = erecP (heap promoted)); rewrite Memory, active_pool; reflexivity|].
  split; [exact DropPool|].
  intros pend group Related Grow Group More.
  cbn [setLocs setLoc heap] in Grow, More. rewrite TablePool in Grow.
  assert (Before : PendR (heap promoted) pend).
  { exact (AguaLPendingDecode.frame _ _ _ C1 A1 Grow Related). }
  destruct (AguaLPendingAppendCall.push_call _ _ _ _ _ _ _ Push) as (_ & _ & _ & Extend).
  specialize (Extend pend group Before Group).
  eapply AguaLPendingDecode.frame; [exact C3|exact A3| |exact Extend].
  rewrite DropPool. exact More.
Qed.

Theorem some_call fuel i v next nt g s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "is_some" [i;v;next;nt;g] s = Ok (values,t) ->
  Appended fuel (heap s) (heap t) i v next g.
Proof.
  intro Call. exact (append_trace _ _ _ _ _ _ _ _
    (proj2 (proj2 (AguaLPendingSome.execution _ _ _ _ _ _ _ _ _ Call)))).
Qed.

End AguaLPendingSomeFrame.
