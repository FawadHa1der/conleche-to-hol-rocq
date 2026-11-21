(** Pointwise environment reads preserve full source guard diagnostics,
    including literal-support and unresolved-name error precedence. *)
From ConLeche Require Import SourceIndex CachedViewGuards SourceDiagnosticGuards.
Unset Implicit Arguments.
Module SourceDiagnosticViewGuards.
Module G:=SourceDiagnosticGuards.
Section Reads.
Variables(a b:SourceIndex.Indexed).
Hypothesis Same:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem unresolved location e:G.unresolved a location e=G.unresolved b location e.
Proof. unfold G.unresolved;rewrite(proj2(CachedViewGuards.literals a b Same));reflexivity. Qed.
Theorem resolve location e:G.resolve a location e=G.resolve b location e.
Proof. unfold G.resolve;rewrite(CachedViewGuards.resolution a b Same e),unresolved;reflexivity. Qed.
Theorem header cv:G.header a cv=G.header b cv.
Proof. unfold G.header;rewrite Same,resolve;reflexivity. Qed.
Theorem value cv val:G.value a cv val=G.value b cv val.
Proof. unfold G.value;rewrite resolve;reflexivity. Qed.
End Reads.
End SourceDiagnosticViewGuards.
Print Assumptions SourceDiagnosticViewGuards.header.
Print Assumptions SourceDiagnosticViewGuards.value.
