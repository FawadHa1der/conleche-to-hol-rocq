(** The prepared output vector selects complete physical declaration rows,
    so it supplies the ordered input relation required by hoisting. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax SourceHoistIndex X64Words AguaL AguaLArenaMemory AguaLFrontFullDeclarationArena
 AguaLPrepareOutput AguaLPrepareOutputLookup AguaLHoistOrderedRows AguaLHoistEnvironment AguaLHoistSourceIndex
 AguaLArenaNameStores AguaLArenaUniverseListPhysical AguaLArenaExprObservation AguaLFrontParamPutRoom.
Import X64Words AguaL AguaLArenaMemory AguaLFrontFullDeclarationArena AguaLPrepareOutput AguaLHoistOrderedRows
 AguaLHoistEnvironment AguaLHoistSourceIndex AguaLArenaNameStores AguaLArenaUniverseListPhysical AguaLArenaExprObservation AguaLFrontParamPutRoom.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistOrderedInitial.
Local Opaque U W add readWord.
Theorem rows levels m order count declarations output:
 FullDeclarationArena levels m declarations->U count=Z.of_nat(List.length output)->
 PreparationOutput m order(W 0)declarations output->OrderedRows levels m order output.
Proof.
 intros[CountArena Arena]Count Output position declaration Found.
 pose proof(AguaLPrepareOutputLookup.zero_at m order declarations output count position declaration Count Output Found)as Read.
 exists(readWord m(tier0 200)(add order(W(Z.of_nat position))));split;[reflexivity|].
 specialize(Arena _ _ Read);rewrite Z2Nat.id in Arena by exact(proj1(U_range _));rewrite W_U in Arena;exact Arena.
Qed.
Theorem environment names levels lists graph nameTable order target count declarations output m:
 NameStores names m->UniverseListsObserved lists m->ExprObserved graph m->ParamReady m->
 IndexMeaning m nameTable(SourceHoistIndex.build output)->FullDeclarationArena levels m declarations->
 U count=Z.of_nat(List.length output)->PreparationOutput m order(W 0)declarations output->U order+U count<=U target->
 Environment names levels lists graph nameTable(SourceHoistIndex.build output)order target count output m.
Proof.
 intros Names Lists Graph Params Index Arena Count Output Order;constructor;try assumption.
 - apply SourceHoistIndex.bounded.
 - exact(rows levels m order count declarations output Arena Count Output).
Qed.
End AguaLHoistOrderedInitial.
Print Assumptions AguaLHoistOrderedInitial.environment.
