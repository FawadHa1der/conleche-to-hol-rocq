(** Equal constant/table reads preserve all rich projection diagnostics. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex CachedViewProjection SourceDiagnosticProjection.
Unset Implicit Arguments.
Module SourceDiagnosticViewProjection.
Module D:=SourceDiagnosticProjection.
Section Reads.
Variables(a b:SourceIndex.Indexed).
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem miss A hasTable T sn i nArgs:
 @D.miss A(SourceIndex.find a)hasTable T sn i nArgs=@D.miss A(SourceIndex.find b)hasTable T sn i nArgs.
Proof. unfold D.miss;rewrite(CachedViewProjection.indexed a b Read);reflexivity. Qed.
Theorem inference sn i pe te:D.projection a sn i pe te=D.projection b sn i pe te.
Proof.
 unfold D.projection;destruct(getAppFn te);try reflexivity.
 rewrite(CachedViewProjection.project a b Table),Table.
 destruct(SourceIndex.findProj b n i);[reflexivity|apply miss].
Qed.
End Reads.
End SourceDiagnosticViewProjection.
Print Assumptions SourceDiagnosticViewProjection.inference.
