(** The clearing model modifies exactly the new upper half, after its
    single header write; its interval premises follow from actual room checks. *)
From Stdlib Require Import ZArith.ZArith Lists.List micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceState AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaGrowArithmetic AguaLArenaGrowZeroEffect AguaLArenaGrowClearModel AguaLArenaGrowComplete
  AguaLArenaClearGeometry AguaLArenaClearBlockInterval.
Import X64Words X64CompilerBin AguaL AguaLBceState AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation AguaLArenaGrowArithmetic
  AguaLArenaGrowZeroEffect AguaLArenaGrowClearModel AguaLArenaGrowComplete AguaLArenaClearGeometry AguaLArenaClearBlockInterval.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaClearEffect.
Local Opaque U W add mul sub evalBin.
Theorem clear_memory_effect schema m tier : TierLayout schema m tier -> growRoom (slotArray schema) tier m ->
  ZeroRange (tierA (slotArray schema) tier)
    (set64 m (tierA (slotArray schema) tier) (W 0) (sub (mul (slotCount (slotArray schema) m tier) (W 2)) (W 8)))
    (clearMemory (slotArray schema) tier m)
    (U (slotOffset (slotArray schema) m tier)+2+2*U (slotCount (slotArray schema) m tier))
    (U (slotOffset (slotArray schema) m tier)+2+4*U (slotCount (slotArray schema) m tier)).
Proof.
  intros Layout Room; pose proof (clear_numeric_room schema m tier Layout Room) as [Double Capacity].
  destruct Layout as [Len [Positive [Multiple [OldRoom Persistent]]]].
  destruct (grow_arithmetic (slotCount (slotArray schema) m tier) (slotOffset (slotArray schema) m tier)
    (Z.of_nat (List.length (words m (tierA (slotArray schema) tier)))) Len Positive Multiple OldRoom)
    as [D [Q [S [E [A [Cursor [Count Cover]]]]]]].
  assert (Iterations:8*Z.of_nat (Z.to_nat (U (evalBin BShr (slotCount (slotArray schema) m tier) (W 2))))=
    2*U (slotCount (slotArray schema) m tier)).
  { rewrite Z2Nat.id by (apply U_range); rewrite Count; exact Cover. }
  unfold clearMemory.
  pose proof (zero_blocks_effect (slotArray schema) tier
    (add (add (slotOffset (slotArray schema) m tier) (W 2)) (mul (slotCount (slotArray schema) m tier) (W 2)))
    (Z.to_nat (U (evalBin BShr (slotCount (slotArray schema) m tier) (W 2))))
    (set64 m (tierA (slotArray schema) tier) (W 0) (sub (mul (slotCount (slotArray schema) m tier) (W 2)) (W 8)))) as Effect.
  rewrite Cursor,Iterations,size_set64 in Effect.
  replace (U (slotOffset (slotArray schema) m tier)+2+4*U (slotCount (slotArray schema) m tier)) with
    (U (slotOffset (slotArray schema) m tier)+2+2*U (slotCount (slotArray schema) m tier)+
      2*U (slotCount (slotArray schema) m tier)) by ring.
  apply Effect; unfold wordModulus; lia.
Qed.
Print Assumptions clear_memory_effect.
End AguaLArenaClearEffect.
