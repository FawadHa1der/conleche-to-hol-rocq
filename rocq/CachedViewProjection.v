(** Projection inference retains exact success and failure at equal views,
    including the indexed-container decline and malformed-index rejection. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall SourceIndex CachedIndexedInference.
Import ListNotations.
Unset Implicit Arguments.
Module CachedViewProjection.
Import BlockInstallation.
Section Reads.
Variables(a b:SourceIndex.Indexed).
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem project n i:SourceIndex.findProj a n i=SourceIndex.findProj b n i.
Proof. unfold SourceIndex.findProj;rewrite Table;reflexivity. Qed.
Theorem indexed T sn i nArgs:
 CachedIndexedInference.indexedStructLike(SourceIndex.find a)T sn i nArgs=
 CachedIndexedInference.indexedStructLike(SourceIndex.find b)T sn i nArgs.
Proof.
 unfold CachedIndexedInference.indexedStructLike;rewrite Read.
 destruct(SourceIndex.find b T)as[ci|];[destruct ci|];try reflexivity.
 destruct(caps_ctors caps)as[|c cs];[reflexivity|];destruct cs;[rewrite Read|];reflexivity.
Qed.
Theorem miss A hasTable T sn i nArgs:
 @CachedIndexedInference.projectionMiss A(SourceIndex.find a)hasTable T sn i nArgs=
 @CachedIndexedInference.projectionMiss A(SourceIndex.find b)hasTable T sn i nArgs.
Proof. unfold CachedIndexedInference.projectionMiss;rewrite indexed;reflexivity. Qed.
Theorem inference sn i pe te:CachedIndexedInference.projection a sn i pe te=CachedIndexedInference.projection b sn i pe te.
Proof.
 unfold CachedIndexedInference.projection;destruct(getAppFn te);try reflexivity.
 rewrite project,Table;destruct(SourceIndex.findProj b n i);[reflexivity|apply miss].
Qed.
End Reads.
End CachedViewProjection.
Print Assumptions CachedViewProjection.inference.
