(** The physical zero/nonzero target representation agrees with the exact
    source target list, including the decision to skip an empty hoist. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepareUsedMeaning SourceHoistTargets.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepareUsedMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistTargetArray.
Definition targetCode(slot:option nat):Z:=match slot with None=>0|Some i=>Z.of_nat(Datatypes.S i)end.
Definition TargetArray m base(target:list(option nat)):=forall position slot,
 nth_error target position=Some slot->
 U(readWord m(tier0 200)(add base(W(Z.of_nat position))))=targetCode slot.
Local Opaque U W add readWord.
Theorem code_zero slot:targetCode slot=0<->slot=None.
Proof. destruct slot;cbn[targetCode];[rewrite Nat2Z.inj_succ;split;[lia|discriminate]|tauto]. Qed.
Theorem empty_cells m base target count:
 U count=Z.of_nat(List.length target)->TargetArray m base target->
 (SourceHoistTargets.empty target=true<->
  forall query,U query<U count->readWord m(tier0 200)(add base query)=W 0).
Proof.
 intros Count Cells;rewrite SourceHoistTargets.empty_spec;split.
 - intros Empty query Inside.
   assert(Position:(Z.to_nat(U query)<List.length target)%nat).
   { apply Nat2Z.inj_lt;rewrite Z2Nat.id by exact(proj1(U_range query));lia. }
   destruct(nth_error target(Z.to_nat(U query)))as[slot|]eqn:Slot.
   2:{ apply nth_error_None in Slot;lia. }
   assert(ZeroSlot:slot=None).
   { pose proof(Empty(Z.to_nat(U query)))as Here;rewrite(nth_error_nth target (Z.to_nat(U query)) None Slot)in Here;exact Here. }
   subst slot;pose proof(Cells _ _ Slot)as Read;cbn[targetCode]in Read.
   assert(Index:W(Z.of_nat(Z.to_nat(U query)))=query).
   { rewrite Z2Nat.id by exact(proj1(U_range query));apply U_injective;rewrite U_W;apply Z.mod_small,U_range. }
   rewrite Index in Read;apply U_injective;rewrite Read,U_W;reflexivity.
 - intros Empty position.
   destruct(nth_error target position)as[slot|]eqn:Slot.
   + rewrite(nth_error_nth target position None Slot).
     assert(Inside:Z.of_nat position<U count).
     { assert(Bound:(position<List.length target)%nat)by(apply nth_error_Some;rewrite Slot;discriminate);lia. }
     pose proof(Cells _ _ Slot)as Read.
     rewrite Empty in Read by(rewrite(preparation_index_unsigned count position Inside);exact Inside).
     rewrite U_W in Read;cbn in Read;apply code_zero;symmetry;exact Read.
   + apply nth_error_None in Slot;apply nth_overflow;exact Slot.
Qed.
End AguaLHoistTargetArray.
Print Assumptions AguaLHoistTargetArray.empty_cells.
