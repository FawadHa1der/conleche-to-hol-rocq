(** Exact equality front-end combinators and elementary certificates. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax CoreDefEq SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticEqualityBasics SourceDiagnosticStructures
 SourceDiagnosticEquality SourceDiagnosticPointwise SourceDiagnosticViewIotaLists.
Unset Implicit Arguments.
Module SourceDiagnosticViewEqualityBasics.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Theorem alternative first first' next next':Same first first'->Same next next'->
 Same(SourceDiagnosticStructures.orElseI first next)(SourceDiagnosticStructures.orElseI first' next').
Proof. intros First Next;unfold SourceDiagnosticStructures.orElseI;apply bind_same;[exact First|intros[]];[apply reflexive|exact Next]. Qed.
Section Calls.
Variables(p q:SourceDiagnosticCore.CoreFns).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Theorem boolean d a:Same(SourceDiagnosticEqualityBasics.boolTrueShortcutI p d a)(SourceDiagnosticEqualityBasics.boolTrueShortcutI q d a).
Proof. unfold SourceDiagnosticEqualityBasics.boolTrueShortcutI;apply bind_same;[exact(normal p q Calls d a)|intro;apply reflexive]. Qed.
Theorem spine d a b:Same(SourceDiagnosticEqualityBasics.defeqSpineI p d a b)(SourceDiagnosticEqualityBasics.defeqSpineI q d a b).
Proof.
 unfold SourceDiagnosticEqualityBasics.defeqSpineI;destruct(getAppFn a),(getAppFn b);try apply reflexive.
 match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;[|apply reflexive].
 apply bind_same;[apply reflexive|intros[[|]|]];try apply reflexive;apply SourceDiagnosticViewIotaLists.list_equal;exact Calls.
Qed.
Theorem offset d a b:Same(SourceDiagnosticEqualityBasics.defeqOffsetI p d a b)(SourceDiagnosticEqualityBasics.defeqOffsetI q d a b).
Proof.
 unfold SourceDiagnosticEqualityBasics.defeqOffsetI;destruct(CoreDefEq.isNatZero a&&CoreDefEq.isNatZero b);[apply reflexive|].
 destruct(CoreDefEq.isLit a&&CoreDefEq.isLit b);[apply reflexive|].
 destruct(CoreDefEq.natPred a)as[x|],(CoreDefEq.natPred b)as[y|];try apply reflexive.
 apply bind_same;[exact(equal p q Calls d x y)|intro;apply reflexive].
Qed.
Theorem unfold_projection d e:Same(SourceDiagnosticEqualityBasics.tryUnfoldProjAppI p d e)(SourceDiagnosticEqualityBasics.tryUnfoldProjAppI q d e).
Proof.
 unfold SourceDiagnosticEqualityBasics.tryUnfoldProjAppI;destruct(CoreDefEq.headIsProj e);[|apply reflexive].
 apply bind_same;[exact(core p q Calls false d e)|intro;apply reflexive].
Qed.
Theorem normalize_pair cheap d next next' a b:(forall x y,Same(next x y)(next' x y))->
 Same(SourceDiagnosticEquality.normalizePair p cheap d next a b)(SourceDiagnosticEquality.normalizePair q cheap d next' a b).
Proof.
 intro Next;unfold SourceDiagnosticEquality.normalizePair;apply bind_same;[exact(core p q Calls cheap d a)|intro a'].
 apply bind_same;[exact(core p q Calls cheap d b)|intro b';apply Next].
Qed.
End Calls.
End SourceDiagnosticViewEqualityBasics.
Print Assumptions SourceDiagnosticViewEqualityBasics.spine.
Print Assumptions SourceDiagnosticViewEqualityBasics.normalize_pair.
