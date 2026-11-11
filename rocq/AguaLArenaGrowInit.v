(** Exact kgrowH4: read the actual scratch generation, reset both deferred
    ranges, and start the top-down sweep at the original slot count. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaGrowMarks.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaGrowMarks.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowInit.
Definition growInit := Seq (Assign 14 (Binary BMul (Ld64 1 (Const (W 62))) (Var 0)))
  (Seq (Assign 18 (Const (W 0))) (Seq (Assign 19 (Const (W 0)))
  (Seq (Assign 20 (Const (W 0))) (Seq (Assign 21 (Const (W 0))) (Assign 3 (Var 2)))))).
Definition growInitState s := setLoc (setLoc (setLoc (setLoc (setLoc (setLoc s 14
  (mul (readWord (heap s) (tier0 1) (W 62)) (locals s 0))) 18 (W 0)) 19 (W 0)) 20 (W 0)) 21 (W 0)) 3 (locals s 2).
Local Opaque U W mul.
Theorem grow_init_success p k s r t : step p k growInit s=Ok (r,t) -> r=Normal /\ t=growInitState s.
Proof.
  cbn [growInit step evalE evalBin bind]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tier0 1)) (U (W 62))) as [v|] eqn:Read;
    cbn [bind setLoc heap locals Nat.eqb]; [|discriminate].
  intro Run; injection Run as Signal State; subst r t; split; [reflexivity|].
  unfold growInitState,readWord,getD; rewrite Read; reflexivity.
Qed.
Theorem grow_init_other s j : j<>3%nat -> j<>14%nat -> j<>18%nat -> j<>19%nat -> j<>20%nat -> j<>21%nat ->
  locals (growInitState s) j=locals s j.
Proof.
  intros H T A B C D; cbn [growInitState setLoc locals].
  rewrite (proj2 (Nat.eqb_neq j 3) H),(proj2 (Nat.eqb_neq j 21) D),
    (proj2 (Nat.eqb_neq j 20) C),(proj2 (Nat.eqb_neq j 19) B),
    (proj2 (Nat.eqb_neq j 18) A),(proj2 (Nat.eqb_neq j 14) T); reflexivity.
Qed.
Theorem grow_init_ranges s : rangesOf (growInitState s)=MarkRanges (W 0) (W 0) (W 0) (W 0).
Proof. reflexivity. Qed.
Print Assumptions grow_init_success.
End AguaLArenaGrowInit.
