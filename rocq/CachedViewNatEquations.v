(** Actual recurrence certification has identical results and cache states
    at equal callbacks and equal post-overlay reads. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex CachedCoreCalls CachedNatEquations
 CachedPointwise CachedViewNatPins.
Unset Implicit Arguments.
Module CachedViewNatEquations.
Import CachedPointwise.
Section Calls.
Variables(p q:CachedCoreCalls.CoreFnsI).
Hypothesis Calls:CachedPointwise.Calls p q.
Theorem certify equations:Same(CachedNatEquations.certify p equations)(CachedNatEquations.certify q equations).
Proof.
 induction equations as[|[a b]rest IH];[apply reflexive|].
 cbn[CachedNatEquations.certify];apply bind_same;[apply(equal p q Calls)|intro ok;destruct ok;[exact IH|apply reflexive]].
Qed.
Theorem structural a b afterA afterB c:
 (forall n,SourceIndex.find afterA n=SourceIndex.find afterB n)->
 Same(CachedNatEquations.structural p a afterA c)(CachedNatEquations.structural q b afterB c).
Proof.
 intro Read;unfold CachedNatEquations.structural;destruct(Name_mem c CoreNative.CoreNative.natOpNames);[|apply reflexive].
 rewrite(CachedViewNatPins.guard afterA afterB Read),(CachedViewNatPins.dependencies afterA afterB Read),Read.
 apply bind_same;[apply reflexive|intro].
 destruct(SourceIndex.find afterB c)as[ci|];[destruct ci|];try apply reflexive.
 apply bind_same;[apply certify|intro;apply reflexive].
Qed.
End Calls.
End CachedViewNatEquations.
Print Assumptions CachedViewNatEquations.structural.
