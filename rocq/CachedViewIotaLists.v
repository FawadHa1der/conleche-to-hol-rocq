(** Exact cached list/index comparison congruence used by recursor firing. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax CachedState CachedCoreCalls CachedIotaLists CachedPointwise.
Unset Implicit Arguments.
Module CachedViewIotaLists.
Import CachedState CachedPointwise.
Section Calls.
Variables(p q:CachedCoreCalls.CoreFnsI).
Hypothesis Calls:CachedPointwise.Calls p q.
Theorem list_equal xs:forall d ys,Same(CachedIotaLists.defEqListI p d xs ys)(CachedIotaLists.defEqListI q d xs ys).
Proof.
 induction xs as[|x xs IH];intros d ys;destruct ys as[|y ys];try apply reflexive.
 cbn[CachedIotaLists.defEqListI];apply bind_same;[exact(equal p q Calls d x y)|intros[]];[apply IH|apply reflexive].
Qed.
Theorem index d mI rP cnP ty args idx:Same(CachedIotaLists.indexI p d mI rP cnP ty args idx)(CachedIotaLists.indexI q d mI rP cnP ty args idx).
Proof.
 unfold CachedIotaLists.indexI;destruct(Nat.eqb mI rP);[apply reflexive|].
 apply bind_same;[apply reflexive|intros[e|]];[apply list_equal|apply reflexive].
Qed.
End Calls.
End CachedViewIotaLists.
Print Assumptions CachedViewIotaLists.index.
