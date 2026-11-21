(** Exact rich type, value, header and deferred group execution at equal
    environment reads. Both diagnostics and successor memo states agree. *)
From ConLeche Require Import Syntax SourceIndex SourceCheckerSplit SourceDiagnosticState SourceDiagnosticCore
 SourceDiagnosticValues SourceDiagnosticDeclarationValues SourceDiagnosticPointwise SourceDiagnosticViewGuards.
Unset Implicit Arguments.
Module SourceDiagnosticViewDeclarations.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Section Calls.
Variables(p q:SourceDiagnosticCore.CoreFns)(a b:SourceIndex.Indexed).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem type_check cv:Same(SourceDiagnosticValues.typeCheck p cv)(SourceDiagnosticValues.typeCheck q cv).
Proof.
 unfold SourceDiagnosticValues.typeCheck;apply bind_same;[apply(infer p q Calls)|intro].
 apply ensure_sort;exact Calls.
Qed.
Theorem value_check kind cv val:Same(SourceDiagnosticValues.valueCheck p kind cv val)(SourceDiagnosticValues.valueCheck q kind cv val).
Proof.
 unfold SourceDiagnosticValues.valueCheck;apply bind_same;[apply(infer p q Calls)|intro vt].
 apply bind_same;[apply(equal p q Calls)|intro;apply reflexive].
Qed.
Theorem constant cv:Same(SourceDiagnosticDeclarationValues.constant p a cv)(SourceDiagnosticDeclarationValues.constant q b cv).
Proof.
 unfold SourceDiagnosticDeclarationValues.constant;rewrite(SourceDiagnosticViewGuards.header a b Read).
 apply bind_same;[apply reflexive|intro];apply bind_same;[apply type_check|intro;apply reflexive].
Qed.
Theorem value kind cv val:Same(SourceDiagnosticDeclarationValues.value p kind a cv val)(SourceDiagnosticDeclarationValues.value q kind b cv val).
Proof.
 unfold SourceDiagnosticDeclarationValues.value;rewrite(SourceDiagnosticViewGuards.value a b Read).
 apply bind_same;[apply reflexive|intro;apply value_check].
Qed.
Theorem group g:Same(SourceDiagnosticValues.group p a g)(SourceDiagnosticValues.group q b g).
Proof.
 unfold SourceDiagnosticValues.group;apply bind_same;[apply type_check|intro u].
 apply bind_same;[|intro;apply value_check].
 destruct(SourceCheckerSplit.kind g);try apply reflexive.
 unfold SourceDiagnosticValues.theoremGuards;rewrite(SourceDiagnosticViewGuards.value a b Read);apply reflexive.
Qed.
End Calls.
End SourceDiagnosticViewDeclarations.
Print Assumptions SourceDiagnosticViewDeclarations.constant.
Print Assumptions SourceDiagnosticViewDeclarations.group.
