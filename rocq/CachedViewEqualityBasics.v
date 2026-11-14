(** Exact equality front-end combinators and elementary certificates. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax CoreDefEq CachedState CachedCoreCalls CachedEqualityBasics CachedAlternatives
 CachedPairNormalization CachedPointwise CachedViewIotaLists.
Unset Implicit Arguments.
Module CachedViewEqualityBasics.
Import CachedState CachedPointwise.
Theorem alternative first first' next next':Same first first'->Same next next'->
 Same(CachedAlternatives.orElseI first next)(CachedAlternatives.orElseI first' next').
Proof. intros First Next;unfold CachedAlternatives.orElseI;apply bind_same;[exact First|intros[]];[apply reflexive|exact Next]. Qed.
Section Calls.
Variables(p q:CachedCoreCalls.CoreFnsI).
Hypothesis Calls:CachedPointwise.Calls p q.
Theorem boolean d a:Same(CachedEqualityBasics.boolTrueShortcutI p d a)(CachedEqualityBasics.boolTrueShortcutI q d a).
Proof. unfold CachedEqualityBasics.boolTrueShortcutI;apply bind_same;[exact(normal p q Calls d a)|intro;apply reflexive]. Qed.
Theorem spine d a b:Same(CachedEqualityBasics.defeqSpineI p d a b)(CachedEqualityBasics.defeqSpineI q d a b).
Proof.
 unfold CachedEqualityBasics.defeqSpineI;destruct(getAppFn a),(getAppFn b);try apply reflexive.
 match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;[|apply reflexive].
 apply bind_same;[apply reflexive|intros[[|]|]];try apply reflexive;apply CachedViewIotaLists.list_equal;exact Calls.
Qed.
Theorem offset d a b:Same(CachedEqualityBasics.defeqOffsetI p d a b)(CachedEqualityBasics.defeqOffsetI q d a b).
Proof.
 unfold CachedEqualityBasics.defeqOffsetI;destruct(CoreDefEq.isNatZero a&&CoreDefEq.isNatZero b);[apply reflexive|].
 destruct(CoreDefEq.isLit a&&CoreDefEq.isLit b);[apply reflexive|].
 destruct(CoreDefEq.natPred a)as[x|],(CoreDefEq.natPred b)as[y|];try apply reflexive.
 apply bind_same;[exact(equal p q Calls d x y)|intro;apply reflexive].
Qed.
Theorem unfold_projection d e:Same(CachedEqualityBasics.tryUnfoldProjAppI p d e)(CachedEqualityBasics.tryUnfoldProjAppI q d e).
Proof.
 unfold CachedEqualityBasics.tryUnfoldProjAppI;destruct(CoreDefEq.headIsProj e);[|apply reflexive].
 apply bind_same;[exact(core p q Calls false d e)|intro;apply reflexive].
Qed.
Theorem normalize_pair cheap d next next' a b:(forall x y,Same(next x y)(next' x y))->
 Same(CachedPairNormalization.runI p cheap d next a b)(CachedPairNormalization.runI q cheap d next' a b).
Proof.
 intro Next;unfold CachedPairNormalization.runI;apply bind_same;[exact(core p q Calls cheap d a)|intro a'].
 apply bind_same;[exact(core p q Calls cheap d b)|intro b';apply Next].
Qed.
End Calls.
End CachedViewEqualityBasics.
Print Assumptions CachedViewEqualityBasics.spine.
Print Assumptions CachedViewEqualityBasics.normalize_pair.
