(** Native Nat dispatch is exactly congruent, including left-to-right
    callbacks, unsupported branches and complete successor cache states. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreNative CachedState CachedCoreCalls CachedGuards
 CachedIndexedInference CachedNative CachedPointwise CachedViewGuards.
Import ListNotations.
Unset Implicit Arguments.
Module CachedViewNative.
Import BlockInstallation CachedState CachedPointwise.
Section Calls.
Variables(p q:CachedCoreCalls.CoreFnsI).
Hypothesis Calls:CachedPointwise.Calls p q.
Theorem unary d a:Same(CachedNative.unary p d a)(CachedNative.unary q d a).
Proof. unfold CachedNative.unary;apply bind_same;[exact(normal p q Calls d a)|intro;apply reflexive]. Qed.
Theorem binary d finish a b:Same(CachedNative.binary p d finish a b)(CachedNative.binary q d finish a b).
Proof.
 unfold CachedNative.binary;apply bind_same;[exact(normal p q Calls d a)|intro wa].
 destruct(CachedGuards.rawNatLitC wa);[|apply reflexive].
 apply bind_same;[exact(normal p q Calls d b)|intro;apply reflexive].
Qed.
Variables(a b:SourceIndex.Indexed).
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Lemma stored c:CachedNative.natOpStoredF a c=CachedNative.natOpStoredF b c.
Proof. unfold CachedNative.natOpStoredF;rewrite Read;reflexivity. Qed.
Theorem reduce d e:Same(CachedNative.reduceNatI p a d e)(CachedNative.reduceNatI q b d e).
Proof.
 unfold CachedNative.reduceNatI;destruct e;try apply reflexive.
 destruct e1;try apply reflexive.
 - destruct l;[|apply reflexive];rewrite(proj1(CachedViewGuards.literals a b Read)).
   destruct(Name_eqb n natSuccName&&CachedIndexedInference.natLitSupportedF b);[apply unary|apply reflexive].
 - destruct e1_1;try apply reflexive;destruct l;[|apply reflexive].
   rewrite stored,(proj1(CachedViewGuards.literals a b Read)).
   destruct(Name_mem n CoreNative.CoreNative.binaryNames&&CachedNative.natOpStoredF b n);[apply binary|].
   destruct(Name_mem n CoreNative.CoreNative.natOpWfNames&&CachedIndexedInference.natLitSupportedF b);[apply binary|apply reflexive].
Qed.
End Calls.
End CachedViewNative.
Print Assumptions CachedViewNative.reduce.
