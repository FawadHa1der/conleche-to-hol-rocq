(** A finite block of member expression groups has common concrete
    reader fuel, derived from every physical readback in the block. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameStores AguaLArenaUniverseListPhysical
 AguaLArenaExprObservation AguaLFrontDeclRowMeaning AguaLFrontFullMemoryExprTable AguaLHoistReadbackFuel AguaLHoistKeyGroups.
Import ListNotations X64Words AguaL AguaLArenaNameStores AguaLArenaUniverseListPhysical
 AguaLArenaExprObservation AguaLFrontDeclRowMeaning AguaLFrontFullMemoryExprTable AguaLHoistKeyGroups.
Unset Implicit Arguments.
Module AguaLHoistGroupReadbackFuel.
Theorem lift names levels lists graph m nf lf nf' lf':
 NameStores names m->UniverseListsObserved lists m->(nf<=nf')%nat->(lf<=lf')%nat->
 forall keys expressions,Forall2(FullMemoryExprMeaning levels graph m nf lf)keys expressions->
 Forall2(FullMemoryExprMeaning levels graph m nf' lf')keys expressions.
Proof.
 intros Names Lists NF LF;apply relation_mono.
 exact(full_memory_expr_meaning_extend names levels lists lists graph graph m m nf lf nf' lf'
 Names Names Lists Lists(fun h xs Found=>Found)(fun h node Found=>Found)NF LF).
Qed.
Theorem common names levels lists graph m groups expressionGroups:
 NameStores names m->UniverseListsObserved lists m->ExprObserved graph m->
 Forall2(Forall2(FullExpressionReadback levels m))groups expressionGroups->
 exists nf lf,Forall2(Forall2(FullMemoryExprMeaning levels graph m nf lf))groups expressionGroups.
Proof.
 intros Names Lists Observed Readbacks;induction Readbacks as[|keys expressions groups expressionGroups Head Tail IH].
 - exists 0,0;constructor.
 - destruct(AguaLHoistReadbackFuel.common names levels lists graph m keys expressions Names Lists Observed Head)as[nf[lf Meanings]].
   destruct IH as[nf'[lf' Rest]];exists(Nat.max nf nf'),(Nat.max lf lf');constructor.
   + exact(lift names levels lists graph m nf lf _ _ Names Lists(Nat.le_max_l _ _)(Nat.le_max_l _ _)keys expressions Meanings).
   + eapply relation_mono;[|exact Rest].
     exact(lift names levels lists graph m nf' lf' _ _ Names Lists(Nat.le_max_r _ _)(Nat.le_max_r _ _)).
Qed.
End AguaLHoistGroupReadbackFuel.
Print Assumptions AguaLHoistGroupReadbackFuel.common.
