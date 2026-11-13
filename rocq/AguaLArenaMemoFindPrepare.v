(** Compositional source sequencing for memo preparation; instruction groups
    are checked once before the full-function proof uses their closed lemmas. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots AguaLFrontIdGet
  AguaLArenaMemoLayout AguaLArenaMemoFindCode AguaLArenaMemoFindRegion AguaLArenaMemoFindState.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots AguaLFrontIdGet
  AguaLArenaMemoLayout AguaLArenaMemoFindCode AguaLArenaMemoFindRegion AguaLArenaMemoFindState.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoFindPrepare.
Lemma step_sequence_three p k a b c d s :
  step p k (Seq a (Seq b (Seq c d))) s=step p k (Seq (Seq a (Seq b c)) d) s.
Proof.
  cbn [step];destruct (step p k a s) as [[r t]|e];cbn [bind];[|reflexivity];destruct r;cbn [bind];try reflexivity.
  destruct (step p k b t) as [[r t']|e];cbn [bind];[|reflexivity];destruct r;reflexivity.
Qed.
Theorem memo_find_hash p k s : step p k memoFindHash s=Ok(Normal,memoHashState s).
Proof. unfold memoFindHash,memoHashState;cbn [step evalE evalBin bind setLoc heap locals Nat.eqb];reflexivity. Qed.
Local Opaque U W evalBin add mul memoFindRegion memoFindLoop memoHashState.
Theorem memo_find_prepared p k schema s r final :
  step p k (memoFindBody schema) s=Ok(r,final) ->
  step p k (Seq (memoFindLoop (memoArray schema)) (Stop (Const (W 0)))) (memoStartState schema s)=Ok(r,final).
Proof.
  intro Run;unfold memoFindBody in Run;cbn [step evalE bind] in Run.
  destruct (ld64 (heap s) (tier0 1) (memoControl schema)) as [stamp|error] eqn:Read;
    cbn [bind] in Run;[|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as StampRead;rewrite <-StampRead in Run.
  change (evalBin BAdd (readWord (heap s) (tier0 1) (memoControl schema)) (W 1)) with (memoStamp schema (heap s)) in Run.
  destruct (step p k (memoFindRegion (memoArray schema)) (setLoc s 3 (memoStamp schema (heap s))))
    as [[signal mid]|error] eqn:Region;cbn [bind] in Run;[|discriminate].
  destruct (memo_find_region p k schema (setLoc s 3 (memoStamp schema (heap s))) signal mid eq_refl Region)
    as [Signal State];subst signal mid;cbn [bind] in Run.
  change (step p k (Seq (Assign 4 (Binary BMul (Var 1) (Const golden)))
    (Seq (Assign 4 (Binary BMul (Binary BAdd (Var 4) (Var 0)) (Const golden)))
    (Seq (Assign 4 (Binary BMulHi (Var 4) (Var 2)))
      (Seq (memoFindLoop (memoArray schema)) (Stop (Const (W 0)))))))
    (memoRegionState schema (setLoc s 3 (memoStamp schema (heap s))))=Ok(r,final)) in Run.
  rewrite step_sequence_three in Run;fold memoFindHash in Run.
  change (bind (step p k memoFindHash (memoRegionState schema (setLoc s 3 (memoStamp schema (heap s)))))
    (fun result=>let '(signal,last):=result in match signal with
      | Normal=>step p k (Seq (memoFindLoop (memoArray schema)) (Stop (Const (W 0)))) last
      | _=>Ok(signal,last) end)=Ok(r,final)) in Run.
  rewrite memo_find_hash in Run;exact Run.
Qed.
Print Assumptions memo_find_prepared.
End AguaLArenaMemoFindPrepare.
