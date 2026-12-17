(** The actual sparse level putter preserves narrow fourth cells.
    Successful rehashes move the old value and the final write uses
    the original third argument. No sparse relation is assumed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaMemoLayout AguaLArenaMemoGeometry AguaLArenaMemoGrowCode
  AguaLArenaMemoGrowBlock AguaLArenaMemoPutCode AguaLArenaMemoPutState
  AguaLArenaMemoPutPrepare AguaLArenaMemoPutRecord AguaLArenaMemoPutReady
  AguaLArenaMemoPutHit AguaLPendingTempHandles AguaLPendingTempListAfterColumn
  AguaCheckerSourcePart030 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaMemoLayout AguaLArenaMemoGeometry AguaLArenaMemoGrowCode
  AguaLArenaMemoGrowBlock AguaLArenaMemoPutCode AguaLArenaMemoPutState
  AguaLArenaMemoPutPrepare AguaLArenaMemoPutRecord AguaLArenaMemoPutReady
  AguaLArenaMemoPutHit AguaLPendingTempHandles AguaLPendingTempListAfterColumn.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterColumnPut.
Local Notation P := AguaCheckerSourceProgram.
Lemma code : lookup P "lsp_put" = Some (exactMemoPut schema (memoGrowBlock schema)).
Proof.
  change (lookup P "lsp_put" = Some AguaCheckerSourceFn0966).
  reflexivity.
Qed.
Local Opaque U W add mul evalBin set64 memoGrowBlock memoPutRecord memoPutStart
  memoPutFresh AguaCheckerSourceProgram.
Lemma fields p k s r t : Column (heap s) ->
  step p k (memoPutRecord schema) s = Ok (r,t) ->
  r = Normal /\ Column (heap t) /\ locals t 2 = locals s 2.
Proof.
  intros Start Run. destruct (memo_put_record _ _ _ _ _ _ Run) as (Flag & Memory & Same & _).
  split;[exact Flag|]. split;[|exact Same]. rewrite Memory. apply fresh. exact Start.
Qed.
Lemma tail p k s r t : Column (heap s) ->
  step p (exec p k) (memoPutTail schema (memoGrowBlock schema)) s = Ok (r,t) ->
  r = Normal /\ Column (heap t) /\ locals t 2 = locals s 2.
Proof.
  intros Start Run. rewrite memo_put_tail_record in Run.
  cbn [step evalC evalE evalCmp bind] in Run.
  destruct (U (evalBin BMul (locals s 8) (W 3)) <?
    U (evalBin BMul (evalBin BAdd (locals s 5) (W 1)) (W 4)));cbn [bind] in Run.
  - destruct (step p (exec p k) (memoGrowBlock schema) s)
      as [[signal mid]|error] eqn:Growth;cbn [bind] in Run;[|discriminate].
    destruct (memo_grow_block _ _ _ _ _ _ Growth)
      as (Flag & Locals & _ & _ & _ & Model & _).
    subst signal. pose proof (grow _ _ _ _ _ _ Model Start) as Next.
    rewrite <- (Locals 2%nat ltac:(repeat constructor)).
    exact (fields _ _ _ _ _ Next Run).
  - exact (fields _ _ _ _ _ Start Run).
Qed.
Lemma prepare p k s r t : Column (heap s) ->
  step p (exec p k) (memoPutFresh schema (memoGrowBlock schema)) s = Ok (r,t) ->
  r = Normal /\ Column (heap t) /\ locals t 2 = locals s 2.
Proof.
  intros Start Run. apply memo_put_prepared in Run.
  rewrite <- (memo_put_start_other schema s 2%nat) by discriminate.
  apply (tail p k (memoPutStart schema s) r t);[|exact Run].
  rewrite memo_put_start_heap. exact Start.
Qed.
Lemma writes p k s r t : Column (heap s) -> Low (locals s 2) ->
  step p (exec p k) (memoPutBody schema (memoGrowBlock schema)) s = Ok (r,t) ->
  Column (heap t).
Proof.
  intros Start Small Run. destruct (X64Words.eqb (locals s 3) (W 0)) eqn:New.
  - unfold memoPutBody in Run. cbn [step evalC evalE evalCmp bind] in Run.
    rewrite New in Run. cbn [bind] in Run.
    destruct (step p (exec p k) (memoPutFresh schema (memoGrowBlock schema)) s)
      as [[signal mid]|error] eqn:Prefix;cbn [bind] in Run;[|discriminate].
    destruct (prepare _ _ _ _ _ Start Prefix) as (Flag & Next & Same). subst signal.
    cbn [bind evalE evalArgs] in Run.
    change (evalBin BAdd (evalBin BMul (locals mid 4) (W 4)) (W 3))
      with (memoAddress (locals mid 4) 3) in Run.
    destruct (bound (memoAddress (locals mid 4) 3) (words (heap mid) (tier0 (memoArray schema))));
      cbn [bind] in Run;[|discriminate].
    injection Run as Reply End. subst t. cbn [setHeap heap]. rewrite Same.
    exact (value _ _ _ Next Small).
  - apply X64Words.eqb_false in New.
    destruct (memo_put_hit_body _ _ _ _ _ _ _ New Run) as (_ & Memory & _).
    rewrite Memory. exact (value _ _ _ Start Small).
Qed.
Theorem put k xs s vs t :
  invoke P (exec P k) "lsp_put" xs s = Ok (vs,t) ->
  Column (heap s) -> Low (localsInit xs 2) -> Column (heap t).
Proof.
  intros Call Start Small.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code Call) as (r & last & Run & _ & Output).
  subst t. destruct k as [|k];[discriminate|]. rewrite exec_unroll in Run.
  exact (writes P k (State (heap s) (localsInit xs)) r last Start Small Run).
Qed.
End AguaLPendingTempListAfterColumnPut.
Print Assumptions AguaLPendingTempListAfterColumnPut.code
  AguaLPendingTempListAfterColumnPut.writes AguaLPendingTempListAfterColumnPut.put.
