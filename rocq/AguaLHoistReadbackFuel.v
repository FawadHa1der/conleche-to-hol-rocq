(** Every finite list of physically decoded expressions admits common
    finite name and level reader fuel, derived from its actual readbacks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameStores AguaLArenaUniverseListPhysical
 AguaLArenaExprObservation AguaLFrontDeclRowMeaning AguaLFrontFullMemoryExprTable.
Import ListNotations X64Words AguaL AguaLArenaNameStores AguaLArenaUniverseListPhysical
 AguaLArenaExprObservation AguaLFrontDeclRowMeaning AguaLFrontFullMemoryExprTable.
Unset Implicit Arguments.
Module AguaLHoistReadbackFuel.
Theorem common names levels lists graph m keys expressions:
 NameStores names m->UniverseListsObserved lists m->ExprObserved graph m->
 Forall2(FullExpressionReadback levels m)keys expressions->
 exists nf lf,Forall2(FullMemoryExprMeaning levels graph m nf lf)keys expressions.
Proof.
 intros Names Lists Observed Readbacks;induction Readbacks as[|key expression keys expressions Head Tail IH].
 - exists 0,0;constructor.
 - destruct Head as[nf[lf[ef Read]]];destruct IH as[nf'[lf' Rest]].
   exists(Nat.max nf nf'),(Nat.max lf lf');constructor.
   + exact(full_memory_expr_meaning_extend names levels lists lists graph graph m m nf lf (Nat.max nf nf')(Nat.max lf lf')
     Names Names Lists Lists(fun h xs Found=>Found)(fun h node Found=>Found)(Nat.le_max_l _ _)(Nat.le_max_l _ _)
     key expression(full_memory_expr_readback levels graph m nf lf ef key expression Observed Read)).
   + assert(Extend:forall h value,FullMemoryExprMeaning levels graph m nf' lf' h value->
       FullMemoryExprMeaning levels graph m(Nat.max nf nf')(Nat.max lf lf')h value).
     { exact(full_memory_expr_meaning_extend names levels lists lists graph graph m m nf' lf'(Nat.max nf nf')(Nat.max lf lf')
       Names Names Lists Lists(fun h xs Found=>Found)(fun h node Found=>Found)(Nat.le_max_r _ _)(Nat.le_max_r _ _)). }
     clear Tail;induction Rest as[|h value hs values Meaning Rest IHRest].
     * constructor.
     * constructor;[apply Extend;exact Meaning|exact IHRest].
Qed.
End AguaLHoistReadbackFuel.
Print Assumptions AguaLHoistReadbackFuel.common.
