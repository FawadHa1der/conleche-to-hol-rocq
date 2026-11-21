(** Generated RHS checking preserves exact execution at equal constructor
    and rule-overlay reads. Both sides retain the actual inference call. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticRecChecks CachedWfPins SourceDiagnosticPointwise SourceDiagnosticViewBlockOps CachedViewGuards.
Unset Implicit Arguments.
Module SourceDiagnosticViewGeneratedRules.
Import SourceDiagnosticRecChecks SourceDiagnosticPointwise.
Section Ops.
Variables(p q:SourceDiagnosticBlockOps.SourceDiagnosticBlockOps.Ops)(aT bT aR bR:SourceIndex.Indexed).
Hypothesis Ops:SourceDiagnosticViewBlockOps.Equal p q.
Hypothesis ReadT:forall n,SourceIndex.find aT n=SourceIndex.find bT n.
Hypothesis ReadR:forall n,SourceIndex.find aR n=SourceIndex.find bR n.
Theorem rule cv n gen:Same(classRuleOk p aT aR cv n gen)(classRuleOk q bT bR cv n gen).
Proof.
 unfold classRuleOk;rewrite(CachedViewGuards.resolution aR bR ReadR).
 do 3(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply(SourceDiagnosticViewBlockOps.infer p q Ops)|intro];apply bind_same;[apply reflexive|intro].
 rewrite(CachedWfPins.all_equal Expr _ _(CachedViewGuards.resolution aT bT ReadT));apply reflexive.
Qed.
Theorem rules g recOf cv c xs:Same(classRulesOk p aT aR g recOf cv c xs)(classRulesOk q bT bR g recOf cv c xs).
Proof.
 induction xs;[apply reflexive|].
 cbn[classRulesOk];apply bind_same;[apply reflexive|intro];apply bind_same;[apply rule|intro].
 apply bind_same;[exact IHxs|intro;apply reflexive].
Qed.
Theorem recursors g recOf cvs:forall cs,
 Same(classRecsRulesOk p aT aR g recOf cvs cs)(classRecsRulesOk q bT bR g recOf cvs cs).
Proof.
 induction cvs as[|cv cvs IH];intros[|c cs];try apply reflexive.
 cbn[classRecsRulesOk];apply bind_same;[apply rules|intro];apply bind_same;[apply IH|intro;apply reflexive].
Qed.
End Ops.
End SourceDiagnosticViewGeneratedRules.
Print Assumptions SourceDiagnosticViewGeneratedRules.recursors.
