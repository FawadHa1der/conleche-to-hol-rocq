(** Exact Nat/string literal conversion across equal indexed views. *)
From ConLeche Require Import Syntax BlockInstall SourceIndex CachedState CachedCoreCalls CachedLiteralReduction
 CachedPointwise CachedViewGuards.
Unset Implicit Arguments.
Module CachedViewLiteralReduction.
Import CachedState CachedPointwise.
Section Reads.
Variables(p q:CachedCoreCalls.CoreFnsI)(a b:SourceIndex.Indexed).
Hypothesis Calls:CachedPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem nat e:Same(CachedLiteralReduction.litToCtorIfNatI a e)(CachedLiteralReduction.litToCtorIfNatI b e).
Proof.
 unfold CachedLiteralReduction.litToCtorIfNatI;rewrite(proj1(CachedViewGuards.literals a b Read));apply reflexive.
Qed.
Theorem major d e:Same(CachedLiteralReduction.litMajorToCtorI p a d e)(CachedLiteralReduction.litMajorToCtorI q b d e).
Proof.
 destruct e;cbn[CachedLiteralReduction.litMajorToCtorI];try apply nat.
 destruct l;[apply nat|];rewrite(proj2(CachedViewGuards.literals a b Read)).
 destruct(CachedIndexedInference.CachedIndexedInference.strLitSupportedF b);[apply(normal p q Calls)|apply reflexive].
Qed.
Theorem projection d e:Same(CachedLiteralReduction.projLitToCtorI p a d e)(CachedLiteralReduction.projLitToCtorI q b d e).
Proof.
 destruct e;cbn[CachedLiteralReduction.projLitToCtorI];try apply reflexive.
 destruct l;[apply reflexive|];rewrite(proj2(CachedViewGuards.literals a b Read)).
 destruct(CachedIndexedInference.CachedIndexedInference.strLitSupportedF b);[apply(normal p q Calls)|apply reflexive].
Qed.
End Reads.
End CachedViewLiteralReduction.
Print Assumptions CachedViewLiteralReduction.major.
