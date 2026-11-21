(** Equal constant lookups preserve all lazy stored reads, including
    distinct missing-definition/recursor/rule diagnostics and memo writes. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex CachedMap CachedState SourceDiagnosticStored SourceDiagnosticUnfold SourceDiagnosticPointwise.
Unset Implicit Arguments.
Module SourceDiagnosticViewReads.
Import SourceDiagnosticPointwise.
Module D:=SourceDiagnosticStored.
Section Reads.
Variables(a b:SourceIndex.Indexed).
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem types n us:Same(D.types a n us)(D.types b n us).
Proof. intro s;unfold D.types,D.memo,D.typeAt;rewrite Read;reflexivity. Qed.
Theorem values n us:Same(D.values a n us)(D.values b n us).
Proof. intro s;unfold D.values,D.memo,D.valueAt;rewrite Read;reflexivity. Qed.
Theorem rules c j us:Same(D.rules a c j us)(D.rules b c j us).
Proof. intro s;unfold D.rules,D.memo,D.rhsAt;rewrite Read;reflexivity. Qed.
Theorem unfold_definition e:Same(SourceDiagnosticUnfold.unfoldDefinition a e)(SourceDiagnosticUnfold.unfoldDefinition b e).
Proof.
 unfold SourceDiagnosticUnfold.unfoldDefinition;destruct(getAppFn e);try apply reflexive.
 rewrite Read;destruct(SourceIndex.find b n)as[ci|];[destruct ci|];try apply reflexive.
 destruct(Nat.eqb(length l)(length(cv_lparams val)));[|apply reflexive].
 apply bind_same;[apply values|intro;apply reflexive].
Qed.
End Reads.
End SourceDiagnosticViewReads.
Print Assumptions SourceDiagnosticViewReads.rules.
Print Assumptions SourceDiagnosticViewReads.unfold_definition.
