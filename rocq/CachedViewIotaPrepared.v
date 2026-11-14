(** Exact prepared-major recursor dispatch, stored RHS reads and application. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex CachedState CachedCoreCalls CachedIotaPrepared CachedPointwise CachedViewReads CachedViewFire.
Unset Implicit Arguments.
Module CachedViewIotaPrepared.
Import CachedState CachedPointwise.
Section Reads.
Variables(p q:CachedCoreCalls.CoreFnsI)(a b:SourceIndex.Indexed).
Hypothesis Calls:CachedPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem prepared mode d c cv mI rP rules us args major:
 Same(CachedIotaPrepared.preparedI mode p a d c cv mI rP rules us args major)
     (CachedIotaPrepared.preparedI mode q b d c cv mI rP rules us args major).
Proof.
 unfold CachedIotaPrepared.preparedI;destruct(getAppFn major);try apply reflexive.
 rewrite Read;destruct(SourceIndex.find b n)as[ci|];[destruct ci|];try apply reflexive.
 destruct(find(fun rl=>Name_eqb(rr_ctor rl)n)rules)as[rl|];[|apply reflexive].
 destruct(Nat.eqb(length(getAppArgs major))(rr_ctorParams rl+rr_nfields rl));[|apply reflexive].
 apply bind_same;[apply CachedViewFire.fire;assumption|intros[]];[|apply reflexive].
 apply bind_same;[apply CachedViewReads.rules;exact Read|intro;apply reflexive].
Qed.
End Reads.
End CachedViewIotaPrepared.
Print Assumptions CachedViewIotaPrepared.prepared.
