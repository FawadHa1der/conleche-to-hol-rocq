(** Actual recurrence certification has identical results and cache states
    at equal callbacks and equal post-overlay reads. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticCore SourceDiagnosticNat
 SourceDiagnosticPointwise CachedViewNatPins.
Unset Implicit Arguments.
Module SourceDiagnosticViewNatEquations.
Import SourceDiagnosticPointwise.
Section Calls.
Variables(p q:SourceDiagnosticCore.CoreFns).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Theorem certify equations:Same(SourceDiagnosticNat.certify p equations)(SourceDiagnosticNat.certify q equations).
Proof.
 induction equations as[|[a b]rest IH];[apply reflexive|].
 cbn[SourceDiagnosticNat.certify];apply bind_same;[apply(equal p q Calls)|intro ok;destruct ok;[exact IH|apply reflexive]].
Qed.
Theorem structural a b afterA afterB c:
 (forall n,SourceIndex.find afterA n=SourceIndex.find afterB n)->
 Same(SourceDiagnosticNat.structural p a afterA c)(SourceDiagnosticNat.structural q b afterB c).
Proof.
 intro Read;unfold SourceDiagnosticNat.structural;destruct(Name_mem c CoreNative.CoreNative.natOpNames);[|apply reflexive].
 rewrite(CachedViewNatPins.guard afterA afterB Read),(CachedViewNatPins.dependencies afterA afterB Read),Read.
 apply bind_same;[apply reflexive|intro].
 destruct(SourceIndex.find afterB c)as[ci|];[destruct ci|];try apply reflexive.
 apply bind_same;[apply certify|intro;apply reflexive].
Qed.
End Calls.
End SourceDiagnosticViewNatEquations.
Print Assumptions SourceDiagnosticViewNatEquations.structural.
