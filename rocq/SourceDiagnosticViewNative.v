(** Exact rich native-Nat dispatch congruence at equal environment reads,
    including operand order, decline messages and successor cached state. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SourceIndex CoreNative CachedGuards CachedIndexedInference CachedNative CachedViewGuards
 SourceDiagnosticCore SourceDiagnosticNative SourceDiagnosticPointwise.
Import ListNotations SourceDiagnosticPointwise.
Unset Implicit Arguments.
Module SourceDiagnosticViewNative.
Module N:=SourceDiagnosticNative.
Section Calls.
Variables(p q:SourceDiagnosticCore.CoreFns).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Theorem unary d a:Same(N.unary p d a)(N.unary q d a).
Proof. unfold N.unary;apply bind_same;[exact(normal p q Calls d a)|intro;apply reflexive]. Qed.
Theorem binary d finish a b:Same(N.binary p d finish a b)(N.binary q d finish a b).
Proof.
 unfold N.binary;apply bind_same;[exact(normal p q Calls d a)|intro wa].
 destruct(CachedGuards.rawNatLitC wa);[|apply reflexive].
 apply bind_same;[exact(normal p q Calls d b)|intro;apply reflexive].
Qed.
Variables(a b:SourceIndex.Indexed).
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Lemma stored c:CachedNative.natOpStoredF a c=CachedNative.natOpStoredF b c.
Proof. unfold CachedNative.natOpStoredF;rewrite Read;reflexivity. Qed.
Theorem reduce d e:Same(N.reduce p a d e)(N.reduce q b d e).
Proof.
 unfold N.reduce;destruct e;try apply reflexive.
 destruct e1;try apply reflexive.
 - destruct l;[|apply reflexive];rewrite(proj1(CachedViewGuards.literals a b Read)).
   destruct(Name_eqb n natSuccName&&CachedIndexedInference.natLitSupportedF b);[apply unary|apply reflexive].
 - destruct e1_1;try apply reflexive;destruct l;[|apply reflexive].
   rewrite stored,(proj1(CachedViewGuards.literals a b Read)).
   destruct(Name_mem n CoreNative.CoreNative.binaryNames&&CachedNative.natOpStoredF b n);[apply binary|].
   destruct(Name_mem n CoreNative.CoreNative.natOpWfNames&&CachedIndexedInference.natLitSupportedF b);[apply binary|apply reflexive].
Qed.
End Calls.
End SourceDiagnosticViewNative.
Print Assumptions SourceDiagnosticViewNative.reduce.
