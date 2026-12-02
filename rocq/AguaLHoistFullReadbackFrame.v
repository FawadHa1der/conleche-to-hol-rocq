(** The complete physical expression reader survives hoisting with its
    concrete name, universe-list, and expression stores kept in sync. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaNameStores AguaLArenaUniverseListPhysical AguaLArenaExprObservation
 AguaLFrontDeclRowMeaning AguaLFrontFullMemoryExprTable AguaLFrontFullTypeReadback AguaLFrontInductiveReadbackFrame
 AguaLHoistFrame AguaLHoistNamesFrame AguaLHoistUniverseFrame AguaLHoistExprFrame.
Import X64Words AguaL AguaLArenaNameStores AguaLArenaUniverseListPhysical AguaLArenaExprObservation
 AguaLFrontDeclRowMeaning AguaLFrontFullMemoryExprTable AguaLFrontFullTypeReadback AguaLFrontInductiveReadbackFrame AguaLHoistFrame.
Unset Implicit Arguments.
Module AguaLHoistFullReadbackFrame.
Theorem expression names levels lists graph before after:
 HoistFrame before after->NameStores names before->UniverseListsObserved lists before->ExprObserved graph before->
 forall handle value,FullExpressionReadback levels before handle value->FullExpressionReadback levels after handle value.
Proof.
 intros Frame Names Lists Observed handle value[nf[lf[ef Read]]].
 pose proof(full_memory_expr_readback levels graph before nf lf ef handle value Observed Read)as Meaning.
 assert(After:FullMemoryExprMeaning levels graph after nf lf handle value).
 { eapply full_memory_expr_meaning_extend;try exact Meaning;try exact Names;try exact Lists;try apply Nat.le_refl.
   - exact(AguaLHoistNamesFrame.stores names before after Frame Names).
   - exact(AguaLHoistUniverseFrame.observed lists before after Frame Lists).
   - intros key fields Found;exact Found.
   - intros key datum Found;exact Found. }
 destruct(full_type_readback levels graph after nf lf handle value(AguaLHoistExprFrame.observed graph before after Frame Observed)After)
 as[ef' Read'];exists nf,lf,ef';exact Read'.
Qed.
Theorem readbacks names levels lists graph before after:
 HoistFrame before after->NameStores names before->UniverseListsObserved lists before->ExprObserved graph before->
 InductiveReadbackFrame levels levels before after.
Proof.
 intros Frame Names Lists Observed;constructor.
 - intros handle value Read;exact(AguaLHoistNamesFrame.name names before after handle value Frame Names Read).
 - exact(expression names levels lists graph before after Frame Names Lists Observed).
Qed.
End AguaLHoistFullReadbackFrame.
Print Assumptions AguaLHoistFullReadbackFrame.readbacks.
