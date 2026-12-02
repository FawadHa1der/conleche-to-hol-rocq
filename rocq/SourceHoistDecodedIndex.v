(** Decoded records retain the first-name index and exactly the same
    dependency graph, including duplicate names and out-of-range defaults. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax AguaLFrontUtf8Declarations SourceHoistIndex SourceHoistEdgeReferences
 SourceHoistDecodedMetadata SourceUsedConstantsDecoded.
Import ListNotations AguaLFrontUtf8Declarations.
Unset Implicit Arguments.
Module SourceHoistDecodedIndex.
Definition Related:=Forall2(fun raw rich=>decodeDeclaration raw=Some rich).
Theorem nth_decoded raw rich:Related raw rich->forall index,
 decodeDeclaration(nth index raw(DeclBasis BasisFalse))=Some(nth index rich(DeclBasis BasisFalse)).
Proof.
 intro Relation;induction Relation as[|head next rest tail Head Tail IH];intro index;destruct index;cbn[nth];auto.
Qed.
Theorem build_from raw rich:Related raw rich->forall index table,
 SourceHoistIndex.buildFrom index rich table=SourceHoistIndex.buildFrom index raw table.
Proof.
 intro Relation;induction Relation as[|head next rest tail Head Tail IH];intros index table;cbn[SourceHoistIndex.buildFrom];[reflexivity|].
 rewrite(SourceHoistDecodedMetadata.names _ _ Head);apply IH.
Qed.
Theorem build raw rich:Related raw rich->SourceHoistIndex.build rich=SourceHoistIndex.build raw.
Proof. intro Relation;apply build_from;exact Relation. Qed.
Theorem edges raw rich:Related raw rich->forall index current chosen,
 In chosen(SourceHoistIndex.edges rich index current)<->In chosen(SourceHoistIndex.edges raw index current).
Proof.
 intros Relation index current chosen;rewrite !SourceHoistEdgeReferences.edges_membership.
 rewrite(build raw rich Relation),(SourceUsedConstantsDecoded.declaration _ _(nth_decoded raw rich Relation current));reflexivity.
Qed.
End SourceHoistDecodedIndex.
Print Assumptions SourceHoistDecodedIndex.build.
Print Assumptions SourceHoistDecodedIndex.edges.
