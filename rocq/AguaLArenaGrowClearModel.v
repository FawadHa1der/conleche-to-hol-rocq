(** Independent memory model of the header update and upper-half zeroing,
    with the exact successful source state needed by the subsequent sweep. *)
From Stdlib Require Import ZArith.ZArith Lists.List micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSlots AguaLArenaRelation AguaLArenaGrowHeadCode AguaLArenaGrowHeadState
  AguaLArenaGrowArithmetic AguaLArenaGrowZeroCode AguaLArenaGrowZeroLoop
  AguaLArenaGrowZeroState AguaLArenaGrowClear.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaGrowHeadCode AguaLArenaGrowHeadState AguaLArenaGrowArithmetic AguaLArenaGrowZeroCode
  AguaLArenaGrowZeroLoop AguaLArenaGrowZeroState AguaLArenaGrowClear.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowClearModel.
Fixpoint zeroBlocks sa tier cursor n m := match n with
| O=>m | Datatypes.S k=>zeroBlocks sa tier (add cursor (W 8)) k (zeroStoresMem sa m tier cursor zeroOffsets) end.
Definition clearMemory sa tier m :=
  let n:=slotCount sa m tier in let ob:=add (slotOffset sa m tier) (W 2) in
  zeroBlocks sa tier (add ob (mul n (W 2))) (Z.to_nat (U (evalBin BShr n (W 2))))
    (set64 m (tierA sa tier) (W 0) (sub (mul n (W 2)) (W 8))).
Definition clearState sa s := let head:=growHeadState sa s in
  zeroIterations sa (Z.to_nat (U (locals head 8))) head.
Local Opaque U W add mul sub evalBin.
Theorem zero_iterations_memory sa n s : heap (zeroIterations sa n s)=
  zeroBlocks sa (locals s 0) (locals s 7) n (heap s).
Proof. revert s; induction n as [|n IH]; intro s; [reflexivity|cbn [zeroIterations zeroBlocks]; rewrite IH; reflexivity]. Qed.
Theorem clear_state_memory sa s : heap (clearState sa s)=clearMemory sa (locals s 0) (heap s).
Proof. unfold clearState; rewrite zero_iterations_memory; reflexivity. Qed.
Theorem clear_state_local sa s j : j<>7%nat -> j<>8%nat -> locals (clearState sa s) j=locals (growHeadState sa s) j.
Proof. intros Seven Eight; unfold clearState; apply zero_iterations_other; assumption. Qed.
Theorem grow_clear_exact p fuel sa s r t : step p (exec p fuel) (growClear sa) s=Ok (r,t) ->
  r=Normal /\ t=clearState sa s.
Proof.
  intro Run; cbn [growClear step] in Run.
  destruct (step p (exec p fuel) (growHead sa) s) as [[signal mid]|err] eqn:Head;
    cbn [bind] in Run; [|discriminate].
  destruct (grow_head_success p (exec p fuel) sa s signal mid Head) as [Signal [State Room]]; subst signal mid.
  exact (grow_zero_loop p (Datatypes.S fuel) sa (growHeadState sa s) r t Run).
Qed.
Theorem clear_state_positive schema s : TierLayout schema (heap s) (locals s 0) ->
  0<U (locals (clearState (slotArray schema) s) 1).
Proof.
  intros [Len [Positive [Multiple [Room Persistent]]]]; rewrite clear_state_local by discriminate.
  change (0<U (mul (slotCount (slotArray schema) (heap s) (locals s 0)) (W 2))).
  destruct (grow_arithmetic (slotCount (slotArray schema) (heap s) (locals s 0))
    (slotOffset (slotArray schema) (heap s) (locals s 0))
    (Z.of_nat (List.length (words (heap s) (tierA (slotArray schema) (locals s 0)))))
    Len Positive Multiple Room) as [Double Other].
  rewrite Double; lia.
Qed.
Print Assumptions grow_clear_exact.
End AguaLArenaGrowClearModel.
