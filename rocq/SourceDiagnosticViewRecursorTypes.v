(** Exact generated-recursion type validation and stored-record stream
    checks at equal views, including all guard and conversion failures. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticRecChecks SourceDiagnosticPointwise
 SourceDiagnosticViewBlockOps SourceDiagnosticViewFormerChecks CachedViewGuards.
Unset Implicit Arguments.
Module SourceDiagnosticViewRecursorTypes.
Import SourceDiagnosticRecChecks SourceDiagnosticPointwise.
Section Ops.
Variables(p q:SourceDiagnosticBlockOps.SourceDiagnosticBlockOps.Ops)(a b:SourceIndex.Indexed).
Hypothesis Ops:SourceDiagnosticViewBlockOps.Equal p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem constant cv:Same(classConstOk p a cv)(classConstOk q b cv).
Proof.
 unfold classConstOk;rewrite Read,(CachedViewGuards.resolution a b Read).
 do 7(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply(SourceDiagnosticViewBlockOps.infer p q Ops)|intro].
 apply bind_same;[apply(SourceDiagnosticViewBlockOps.sort p q Ops)|intro;apply reflexive].
Qed.
Theorem one g k rc cv c:Same(classRecTyOk p a g k rc cv c)(classRecTyOk q b g k rc cv c).
Proof.
 unfold classRecTyOk;do 3(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply constant|intro];apply bind_same;[apply(SourceDiagnosticViewBlockOps.equal p q Ops)|intro;apply reflexive].
Qed.
Theorem types g k rcs:forall cvs cs,Same(classRecTysOk p a g k rcs cvs cs)(classRecTysOk q b g k rcs cvs cs).
Proof.
 induction rcs as[|rc rcs IH];intros[|cv cvs][|c cs];try apply reflexive.
 cbn[classRecTysOk];apply bind_same;[apply one|intro];apply bind_same;[apply IH|intro;apply reflexive].
Qed.
Theorem stream rcs:Same(classStreamRecs p a rcs)(classStreamRecs q b rcs).
Proof.
 induction rcs;[apply reflexive|].
 cbn[classStreamRecs];apply bind_same;[apply SourceDiagnosticViewFormerChecks.constant;assumption|intro].
 apply bind_same;[exact IHrcs|intro;apply reflexive].
Qed.
End Ops.
End SourceDiagnosticViewRecursorTypes.
Print Assumptions SourceDiagnosticViewRecursorTypes.types.
Print Assumptions SourceDiagnosticViewRecursorTypes.stream.
