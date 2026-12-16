(** Both LQ writers preserve the stamp bound for arbitrary successful
    invocations. The put argument may even point outside the active
    region. No proposition about the comparison or the caller is used. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoGeometry
  AguaLArenaMemoGrowCode AguaLArenaMemoGrowBlock
  AguaLArenaMemoPutCode AguaLArenaMemoPutState AguaLArenaMemoPutPrepare
  AguaLArenaMemoPutRecord AguaLArenaMemoPutReady AguaLArenaMemoPutHit
  AguaLArenaMemoClearCode AguaLArenaMemoClearFrame
  AguaLPendingLevelMemo AguaLPendingLqInvoke AguaLPendingLqReset
  AguaLPendingStampMemory AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoGeometry
  AguaLArenaMemoGrowCode AguaLArenaMemoGrowBlock
  AguaLArenaMemoPutCode AguaLArenaMemoPutState AguaLArenaMemoPutPrepare
  AguaLArenaMemoPutRecord AguaLArenaMemoPutReady AguaLArenaMemoPutHit
  AguaLArenaMemoClearCode AguaLArenaMemoClearFrame
  AguaLPendingLevelMemo AguaLPendingLqReset AguaLPendingStampMemory.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingStampPut.
Local Opaque U W add mul evalBin set64 memoGrowBlock memoPutRecord memoPutStart
  memoPutFresh AguaCheckerSourceProgram.

Lemma record p k s r final :
  Bounded (heap s) -> locals s 6 = memoStamp schema (heap s) ->
  step p k (memoPutRecord schema) s = Ok (r,final) ->
  r = Normal /\ Bounded (heap final).
Proof.
  intros Good Epoch Run.
  destruct (memo_put_record p k schema s r final Run) as (Signal & Memory & _).
  split; [exact Signal|]. rewrite Memory,Epoch.
  exact (proj2 (AguaLPendingStampMemory.prefix (memoStamp schema (heap s)) (heap s)
    (locals s 4) (locals s 0) (locals s 1) (add (locals s 5) (W 1)) (conj eq_refl Good))).
Qed.

Lemma tail p fuel s r final :
  Bounded (heap s) -> locals s 6 = memoStamp schema (heap s) ->
  step p (exec p fuel) (memoPutTail schema (memoGrowBlock schema)) s = Ok (r,final) ->
  r = Normal /\ Bounded (heap final).
Proof.
  intros Good Epoch Run. rewrite memo_put_tail_record in Run.
  cbn [step evalC evalE evalCmp bind] in Run.
  destruct (U (evalBin BMul (locals s 8) (W 3)) <?
    U (evalBin BMul (evalBin BAdd (locals s 5) (W 1)) (W 4))); cbn [bind] in Run.
  - destruct (step p (exec p fuel) (memoGrowBlock schema) s)
      as [[signal mid]|error] eqn:Growth; cbn [bind] in Run; [|discriminate].
    destruct (memo_grow_block p fuel schema s signal mid Growth)
      as (Signal & _ & E & _ & _ & Model & _).
    subst signal. rewrite Epoch in E,Model.
    destruct (AguaLPendingStampMemory.grow _ _ _ _ _ _ (conj eq_refl Good) Model)
      as [Same Kept].
    exact (record p (exec p fuel) mid r final Kept (eq_trans E (eq_sym Same)) Run).
  - exact (record _ _ _ _ _ Good Epoch Run).
Qed.

Lemma fresh p fuel s r final :
  Bounded (heap s) ->
  step p (exec p fuel) (memoPutFresh schema (memoGrowBlock schema)) s = Ok (r,final) ->
  r = Normal /\ Bounded (heap final).
Proof.
  intros Good Run. apply memo_put_prepared in Run.
  apply (tail p fuel (memoPutStart schema s) r final); [| |exact Run].
  - rewrite memo_put_start_heap. exact Good.
  - rewrite memo_put_start_heap. exact (memo_put_start_stamp _ _).
Qed.

Lemma value m slot v :
  Bounded m -> Bounded (set64 m (tier0 (memoArray schema)) (memoAddress slot 3) v).
Proof.
  intro Good.
  exact (proj2 (AguaLPendingStampMemory.field (memoStamp schema m) m slot 3 v
    ltac:(lia) (conj eq_refl Good))).
Qed.

Lemma body_safe p fuel s r final :
  Bounded (heap s) ->
  step p (exec p fuel) (memoPutBody schema (memoGrowBlock schema)) s = Ok (r,final) ->
  Bounded (heap final).
Proof.
  intros Good Run. destruct (X64Words.eqb (locals s 3) (W 0)) eqn:New.
  - unfold memoPutBody in Run. cbn [step evalC evalE evalCmp bind] in Run.
    rewrite New in Run. cbn [bind] in Run.
    destruct (step p (exec p fuel) (memoPutFresh schema (memoGrowBlock schema)) s)
      as [[signal mid]|error] eqn:Prefix; cbn [bind] in Run; [|discriminate].
    destruct (fresh _ _ _ _ _ Good Prefix) as [Signal Valid]. subst signal.
    cbn [bind evalE evalArgs] in Run.
    change (evalBin BAdd (evalBin BMul (locals mid 4) (W 4)) (W 3))
      with (memoAddress (locals mid 4) 3) in Run.
    destruct (bound (memoAddress (locals mid 4) 3) (words (heap mid) (tier0 (memoArray schema))));
      cbn [bind] in Run; [|discriminate].
    injection Run as Reply Last. subst final. exact (value (heap mid) (locals mid 4) (locals mid 2) Valid).
  - apply X64Words.eqb_false in New.
    destruct (memo_put_hit_body _ _ _ _ _ _ _ New Run) as (_ & Memory & _).
    rewrite Memory. exact (value (heap s) (locals s 4) (locals s 2) Good).
Qed.

Theorem put k args s ws t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "lq_put" args s = Ok (ws,t) ->
  Bounded (heap s) -> Bounded (heap t).
Proof.
  intros Call Good.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingLqInvoke.put_code Call)
    as (r & last & Run & _ & Output).
  subst t. destruct k as [|k]; [discriminate|]. rewrite exec_unroll in Run.
  exact (body_safe AguaCheckerSourceProgram k (State (heap s) (localsInit args))
    r last Good Run).
Qed.

Theorem clear k args s ws t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "lq_clear" args s = Ok (ws,t) ->
  Bounded (heap s) -> Bounded (heap t).
Proof.
  intros Call [Header Slots].
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingLqReset.clear_code Call)
    as (r & last & Run & _ & Output).
  destruct k as [|k]; [discriminate|]. rewrite exec_unroll in Run.
  destruct (memo_clear_body AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    schema (State (heap s) (localsInit args)) r last Run)
    as (_ & Last & Guard & Bound & _).
  subst t last. cbn [heap setHeap] in Guard,Bound |- *.
  assert (Growth : U (memoStamp schema (memoClearMemory schema (heap s))) =
      U (memoStamp schema (heap s)) + 1).
  { rewrite memo_clear_stamp by exact Bound. unfold memoStamp. exact (next_stamp _ Guard). }
  split.
  - assert (Kept : readWord (memoClearMemory schema (heap s)) (tier0 105) (W 0) =
                   readWord (heap s) (tier0 105) (W 0)).
    { unfold readWord. rewrite memo_clear_arrays by discriminate. reflexivity. }
    rewrite Kept,Growth. lia.
  - intros j Small. rewrite memo_clear_slots in Small by discriminate.
    rewrite memo_clear_slot_stamp by discriminate. rewrite Growth.
    pose proof (Slots _ Small). lia.
Qed.
End AguaLPendingStampPut.
Print Assumptions AguaLPendingStampPut.body_safe AguaLPendingStampPut.put
  AguaLPendingStampPut.clear.
