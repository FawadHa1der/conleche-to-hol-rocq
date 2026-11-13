(** Exact fresh-record store suffix shared by growing and non-growing puts. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemoLayout AguaLArenaMemoGeometry
  AguaLArenaMemoFreshMemory AguaLArenaMemoPutNoGrow.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemoLayout AguaLArenaMemoGeometry
  AguaLArenaMemoFreshMemory AguaLArenaMemoPutNoGrow.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoPutRecord.
Definition memoPutRecord schema :=
  Seq (Assign 3 (Binary BMul (Var 4) (Const (W 4))))
  (Seq (St64 (memoArray schema) (Var 3) (Var 6))
  (Seq (St64 (memoArray schema) (Binary BAdd (Var 3) (Const (W 1))) (Var 0))
  (Seq (St64 (memoArray schema) (Binary BAdd (Var 3) (Const (W 2))) (Var 1))
    (St64 1 (Const (add (memoControl schema) (W 1))) (Binary BAdd (Var 5) (Const (W 1))))))).
Local Opaque U W evalBin add mul.
Theorem memo_put_record p k schema s r final :
  step p k (memoPutRecord schema) s=Ok(r,final) ->
  r=Normal /\ heap final=memoFreshPrefix schema (heap s) (locals s 4) (locals s 6)
    (locals s 0) (locals s 1) (add (locals s 5) (W 1)) /\
  locals final 2=locals s 2 /\ locals final 4=locals s 4.
Proof.
  intro Run;unfold memoPutRecord in Run;cbn [step evalE bind setLoc locals heap Nat.eqb] in Run.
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
Print Assumptions memo_put_record.
End AguaLArenaMemoPutRecord.
