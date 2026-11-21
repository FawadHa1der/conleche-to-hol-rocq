(** All stuck equality branches: string constructors, local identities,
    constant/application congruence, lambda eta and ordered certificates. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticStuck SourceDiagnosticStuck
 SourceDiagnosticPointwise CachedViewGuards SourceDiagnosticViewIotaLists SourceDiagnosticViewEqualityBasics SourceDiagnosticViewStructure SourceDiagnosticViewEta.
Unset Implicit Arguments.
Module SourceDiagnosticViewStuck.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Section Reads.
Variables(p q:SourceDiagnosticCore.CoreFns)(a b:SourceIndex.Indexed).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem apps d x y:Same(SourceDiagnosticStuck.appsI p d x y)(SourceDiagnosticStuck.appsI q d x y).
Proof.
 unfold SourceDiagnosticStuck.appsI;destruct(Nat.eqb(length(getAppArgs x))(length(getAppArgs y)));[|apply reflexive].
 apply bind_same;[apply(equal p q Calls)|intros[]];[apply SourceDiagnosticViewIotaLists.list_equal;exact Calls|apply reflexive].
Qed.
Ltac finish := first[
 apply reflexive|
 apply SourceDiagnosticViewStructure.stuck;assumption|
 apply(equal p q Calls)|
 apply SourceDiagnosticViewEta.eta;exact Calls|
 apply apps].
Theorem stuck mode d x y:Same(SourceDiagnosticStuck.stuckI mode p a d x y)(SourceDiagnosticStuck.stuckI mode q b d x y).
Proof.
 destruct x;destruct y;cbn[SourceDiagnosticStuck.stuckI];try finish;
 try(apply SourceDiagnosticViewEqualityBasics.alternative;finish).
 all:repeat first[
   progress rewrite(proj2(CachedViewGuards.literals a b Read))|
   match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end|
   match goal with |-Same(match ?z with _=>_ end)(match ?z with _=>_ end)=>destruct z end];
   try finish;try(apply SourceDiagnosticViewEqualityBasics.alternative;finish).
Qed.
End Reads.
End SourceDiagnosticViewStuck.
Print Assumptions SourceDiagnosticViewStuck.stuck.
