(** Actual fresh-put execution when its fixed-width growth comparison is
    false. Checked writes follow the exact source order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemoLayout AguaLArenaMemoGeometry
  AguaLArenaMemoFreshMemory AguaLArenaMemoPutCode AguaLArenaMemoPutState AguaLArenaMemoPutPrepare.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemoLayout AguaLArenaMemoGeometry
  AguaLArenaMemoFreshMemory AguaLArenaMemoPutCode AguaLArenaMemoPutState AguaLArenaMemoPutPrepare.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoPutNoGrow.
Definition memoFreshPrefix schema m slot epoch key1 key2 count :=
  set64 (memoFreshHead schema m slot epoch key1 key2) (tier0 1) (add (memoControl schema) (W 1)) count.
Local Opaque U W evalBin add mul.
Theorem memo_put_tail_nogrow p k schema grow s r final :
  (U (mul (locals s 8) (W 3)) <? U (mul (add (locals s 5) (W 1)) (W 4)))=false ->
  step p k (memoPutTail schema grow) s=Ok(r,final) ->
  r=Normal /\ heap final=memoFreshPrefix schema (heap s) (locals s 4) (locals s 6)
    (locals s 0) (locals s 1) (add (locals s 5) (W 1)) /\
  locals final 2=locals s 2 /\ locals final 4=locals s 4.
Proof.
  intros NoGrow Run;unfold memoPutTail in Run;cbn [step evalC evalE evalCmp bind] in Run.
  change (evalBin BMul (locals s 8) (W 3)) with (mul (locals s 8) (W 3)) in Run.
  change (evalBin BMul (evalBin BAdd (locals s 5) (W 1)) (W 4)) with (mul (add (locals s 5) (W 1)) (W 4)) in Run.
  rewrite NoGrow in Run;cbn [bind heap locals setLoc Nat.eqb] in Run.
  change (evalBin BMul (locals s 4) (W 4)) with (mul (locals s 4) (W 4)) in Run.
  destruct (bound (mul (locals s 4) (W 4)) (words (heap s) (tier0 (memoArray schema)))) eqn:Epoch;
    cbn [bind heap locals setLoc setHeap Nat.eqb] in Run;[|discriminate].
  change (evalBin BAdd (mul (locals s 4) (W 4)) (W 1)) with (add (mul (locals s 4) (W 4)) (W 1)) in Run.
  destruct (bound (add (mul (locals s 4) (W 4)) (W 1))
    (words (set64 (heap s) (tier0 (memoArray schema)) (mul (locals s 4) (W 4)) (locals s 6)) (tier0 (memoArray schema)))) eqn:Key1;
    cbn [bind heap locals setLoc setHeap Nat.eqb] in Run;[|discriminate].
  change (evalBin BAdd (mul (locals s 4) (W 4)) (W 2)) with (add (mul (locals s 4) (W 4)) (W 2)) in Run.
  destruct (bound (add (mul (locals s 4) (W 4)) (W 2))
    (words (set64 (set64 (heap s) (tier0 (memoArray schema)) (mul (locals s 4) (W 4)) (locals s 6))
      (tier0 (memoArray schema)) (add (mul (locals s 4) (W 4)) (W 1)) (locals s 0)) (tier0 (memoArray schema)))) eqn:Key2;
    cbn [bind heap locals setLoc setHeap Nat.eqb] in Run;[|discriminate].
  match type of Run with context [bound ?i ?xs] => destruct (bound i xs) eqn:Control end;
    cbn [bind heap locals setLoc setHeap Nat.eqb] in Run;[|discriminate].
  injection Run as Signal Output;subst r final;split;[reflexivity|split;[|split;reflexivity]].
  unfold memoFreshPrefix,memoFreshHead,memoAddress;rewrite add_zero;reflexivity.
Qed.
Theorem memo_put_fresh_nogrow p k schema grow s r final :
  memoGrowNeeded schema (heap s)=false -> step p k (memoPutFresh schema grow) s=Ok(r,final) ->
  r=Normal /\ heap final=memoFreshPrefix schema (heap s) (locals s 4) (memoStamp schema (heap s))
    (locals s 0) (locals s 1) (add (memoLiveCount schema (heap s)) (W 1)) /\
  locals final 2=locals s 2 /\ locals final 4=locals s 4.
Proof.
  intros NoGrow Run;apply memo_put_prepared in Run.
  assert (Guard:(U (mul (locals (memoPutStart schema s) 8) (W 3)) <?
    U (mul (add (locals (memoPutStart schema s) 5) (W 1)) (W 4)))=false).
  { rewrite memo_put_start_count,memo_put_start_live_count;exact NoGrow. }
  pose proof (memo_put_tail_nogrow p k schema grow (memoPutStart schema s) r final Guard Run) as Result.
  rewrite memo_put_start_heap,memo_put_start_stamp,memo_put_start_live_count in Result.
  repeat rewrite memo_put_start_other in Result by discriminate;exact Result.
Qed.
Print Assumptions memo_put_fresh_nogrow.
End AguaLArenaMemoPutNoGrow.
