(** Compositional evaluation of the putter prefix up to its exact growth
    guard. Successful checked loads provide all modeled control values. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoPutCode AguaLArenaMemoPutRegion AguaLArenaMemoPutState AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoPutCode AguaLArenaMemoPutRegion AguaLArenaMemoPutState AguaLFrontIdGet.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoPutPrepare.
Definition memoPutTail schema grow :=
  Seq (Ite (Compare Ult (Binary BMul (Var 8) (Const (W 3)))
    (Binary BMul (Binary BAdd (Var 5) (Const (W 1))) (Const (W 4)))) grow Skip)
  (Seq (Assign 3 (Binary BMul (Var 4) (Const (W 4))))
  (Seq (St64 (memoArray schema) (Var 3) (Var 6))
  (Seq (St64 (memoArray schema) (Binary BAdd (Var 3) (Const (W 1))) (Var 0))
  (Seq (St64 (memoArray schema) (Binary BAdd (Var 3) (Const (W 2))) (Var 1))
    (St64 1 (Const (add (memoControl schema) (W 1))) (Binary BAdd (Var 5) (Const (W 1)))))))).
Local Opaque U W evalBin add mul memoPutRegion.
Theorem memo_put_prepared p k schema grow s r final :
  step p k (memoPutFresh schema grow) s=Ok(r,final) ->
  step p k (memoPutTail schema grow) (memoPutStart schema s)=Ok(r,final).
Proof.
  intro Run;unfold memoPutFresh in Run;cbn [step evalE bind] in Run.
  destruct (ld64 (heap s) (tier0 1) (add (memoControl schema) (W 1))) as [live|error] eqn:Live;
    cbn [bind heap setLoc] in Run;[|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Live) as LiveRead;rewrite <-LiveRead in Run;fold (memoLiveCount schema (heap s)) in Run.
  destruct (ld64 (heap s) (tier0 1) (memoControl schema)) as [epoch|error] eqn:Epoch;
    cbn [bind] in Run;[|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Epoch) as EpochRead;rewrite <-EpochRead in Run.
  change (evalBin BAdd (readWord (heap s) (tier0 1) (memoControl schema)) (W 1)) with (memoStamp schema (heap s)) in Run.
  destruct (step p k (memoPutRegion schema)
    (setLoc (setLoc s 5 (memoLiveCount schema (heap s))) 6 (memoStamp schema (heap s))))
    as [[signal mid]|error] eqn:Region;cbn [bind] in Run;[|discriminate].
  destruct (memo_put_region p k schema
    (setLoc (setLoc s 5 (memoLiveCount schema (heap s))) 6 (memoStamp schema (heap s))) signal mid eq_refl Region)
    as [Signal State];subst signal mid;exact Run.
Qed.
Print Assumptions memo_put_prepared.
End AguaLArenaMemoPutPrepare.
