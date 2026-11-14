(** All stuck equality branches: string constructors, local identities,
    constant/application congruence, lambda eta and ordered certificates. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SourceIndex CachedState CachedCoreCalls CachedCongruence CachedStuckEquality
 CachedPointwise CachedViewGuards CachedViewIotaLists CachedViewEqualityBasics CachedViewStructure CachedViewEta.
Unset Implicit Arguments.
Module CachedViewStuck.
Import CachedState CachedPointwise.
Section Reads.
Variables(p q:CachedCoreCalls.CoreFnsI)(a b:SourceIndex.Indexed).
Hypothesis Calls:CachedPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem apps d x y:Same(CachedCongruence.appsI p d x y)(CachedCongruence.appsI q d x y).
Proof.
 unfold CachedCongruence.appsI;destruct(Nat.eqb(length(getAppArgs x))(length(getAppArgs y)));[|apply reflexive].
 apply bind_same;[apply(equal p q Calls)|intros[]];[apply CachedViewIotaLists.list_equal;exact Calls|apply reflexive].
Qed.
Ltac finish := first[
 apply reflexive|
 apply CachedViewStructure.stuck;assumption|
 apply(equal p q Calls)|
 apply CachedViewEta.eta;exact Calls|
 apply apps].
Theorem stuck mode d x y:Same(CachedStuckEquality.stuckI mode p a d x y)(CachedStuckEquality.stuckI mode q b d x y).
Proof.
 destruct x;destruct y;cbn[CachedStuckEquality.stuckI];try finish;
 try(apply CachedViewEqualityBasics.alternative;finish).
 all:repeat first[
   progress rewrite(proj2(CachedViewGuards.literals a b Read))|
   match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end|
   match goal with |-Same(match ?z with _=>_ end)(match ?z with _=>_ end)=>destruct z end];
   try finish;try(apply CachedViewEqualityBasics.alternative;finish).
Qed.
End Reads.
End CachedViewStuck.
Print Assumptions CachedViewStuck.stuck.
