(** A physical-handle traversal of the source declaration's expression
    list has exactly its original used-constant and dependency-edge set. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax X64Words AguaLArenaExprGraph AguaLArenaExprMeaningExtension
 SourceUsedConstants SourceUsedConstantsReferences SourceUsedConstantsSequence SourceUsedConstantsDeclarations
 AguaLHoistHandleModel AguaLHoistHandleCoverageState AguaLHoistHandleCoverage AguaLHoistHandleSoundness.
Import ListNotations X64Words AguaLArenaExprGraph AguaLArenaExprMeaningExtension
 SourceUsedConstantsReferences SourceUsedConstantsSequence SourceUsedConstantsDeclarations
 AguaLHoistHandleModel AguaLHoistHandleCoverageState.
Unset Implicit Arguments.
Module AguaLHoistHandleDeclarations.
Theorem sequence_membership names levels lists graph keys expressions finalSeen finalNames:
 Forall2(FrontExprMeaning names levels lists graph)keys expressions->Runs names graph[][]keys finalSeen finalNames->
 forall name,In name finalNames<->In name(referencesMany expressions).
Proof.
 intros Meanings Run name;split.
 - intro Member;destruct(proj2(AguaLHoistHandleSoundness.sound names levels lists graph)[][]keys finalSeen finalNames Run expressions Meanings name Member)
   as[Impossible|Reference];[contradiction|exact Reference].
 - assert(Above:Forall(fun expression=>HandleAbove names levels lists graph expression[])expressions).
   { apply Forall_forall;intros expression Member old value Outside;contradiction. }
   exact(proj2(proj2(AguaLHoistHandleCoverage.complete names levels lists graph)[][]keys finalSeen finalNames Run expressions[]Meanings Above
    ltac:(intros old value Member;contradiction))name).
Qed.
Theorem declaration_membership names levels lists graph keys declaration finalSeen finalNames:
 Forall2(FrontExprMeaning names levels lists graph)keys(declarationExpressions declaration)->Runs names graph[][]keys finalSeen finalNames->
 forall name,In name finalNames<->In name(SourceUsedConstants.used declaration).
Proof.
 intros Meanings Run name;rewrite SourceUsedConstantsDeclarations.exact_membership;apply(sequence_membership _ _ _ _ _ _ _ _ Meanings Run).
Qed.
End AguaLHoistHandleDeclarations.
Print Assumptions AguaLHoistHandleDeclarations.declaration_membership.
