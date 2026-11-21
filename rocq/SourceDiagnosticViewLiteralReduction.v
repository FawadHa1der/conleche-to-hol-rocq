(** Exact Nat/string literal conversion across equal indexed views. *)
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticRescueCalls
 SourceDiagnosticPointwise CachedViewGuards.
Unset Implicit Arguments.
Module SourceDiagnosticViewLiteralReduction.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Section Reads.
Variables(p q:SourceDiagnosticCore.CoreFns)(a b:SourceIndex.Indexed).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem nat e:Same(SourceDiagnosticRescueCalls.litToCtorIfNatI a e)(SourceDiagnosticRescueCalls.litToCtorIfNatI b e).
Proof.
 unfold SourceDiagnosticRescueCalls.litToCtorIfNatI;rewrite(proj1(CachedViewGuards.literals a b Read));apply reflexive.
Qed.
Theorem major d e:Same(SourceDiagnosticRescueCalls.litMajorToCtorI p a d e)(SourceDiagnosticRescueCalls.litMajorToCtorI q b d e).
Proof.
 destruct e;cbn[SourceDiagnosticRescueCalls.litMajorToCtorI];try apply nat.
 destruct l;[apply nat|];rewrite(proj2(CachedViewGuards.literals a b Read)).
 destruct(CachedIndexedInference.CachedIndexedInference.strLitSupportedF b);[apply(normal p q Calls)|apply reflexive].
Qed.
Theorem projection d e:Same(SourceDiagnosticRescueCalls.projLitToCtorI p a d e)(SourceDiagnosticRescueCalls.projLitToCtorI q b d e).
Proof.
 destruct e;cbn[SourceDiagnosticRescueCalls.projLitToCtorI];try apply reflexive.
 destruct l;[apply reflexive|];rewrite(proj2(CachedViewGuards.literals a b Read)).
 destruct(CachedIndexedInference.CachedIndexedInference.strLitSupportedF b);[apply(normal p q Calls)|apply reflexive].
Qed.
End Reads.
End SourceDiagnosticViewLiteralReduction.
Print Assumptions SourceDiagnosticViewLiteralReduction.major.
