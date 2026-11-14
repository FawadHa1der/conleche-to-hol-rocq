(** Exact K, eta and And post-type major-conversion branches. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SourceIndex CachedState CachedCoreCalls CachedMajorTypes CachedMajorBranches
 CachedPointwise CachedViewFabrication CachedViewMajorGuards.
Unset Implicit Arguments.
Module CachedViewMajorBranches.
Import CachedState CachedPointwise.
Section Reads.
Variables(p q:CachedCoreCalls.CoreFnsI)(a b:SourceIndex.Indexed).
Hypothesis Calls:CachedPointwise.Calls p q.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem major_type d major:Same(CachedMajorTypes.typeI p d major)(CachedMajorTypes.typeI q d major).
Proof.
 unfold CachedMajorTypes.typeI;apply bind_same;[exact(infer_io p q Calls d major)|intro tm;exact(normal p q Calls d tm)].
Qed.
Theorem after mode d branch rl cvj cnP T cvT caps major tmaj:
 Same(CachedMajorBranches.afterI mode p a d branch rl cvj cnP T cvT caps major tmaj)
     (CachedMajorBranches.afterI mode q b d branch rl cvj cnP T cvT caps major tmaj).
Proof.
 unfold CachedMajorBranches.afterI;destruct(getAppFn tmaj);try apply reflexive;destruct branch.
 - repeat match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;
   try apply reflexive;apply CachedViewFabrication.checked;exact Calls.
 - rewrite(CachedViewMajorGuards.tower a b Table);apply reflexive.
 - rewrite(CachedViewMajorGuards.and_rescue a b Table).
   match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;
   [apply CachedViewFabrication.checked;exact Calls|apply reflexive].
Qed.
End Reads.
End CachedViewMajorBranches.
Print Assumptions CachedViewMajorBranches.after.
