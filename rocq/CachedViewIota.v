(** Full recursor reduction equality at pointwise equal views/callbacks. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SourceIndex IotaExecution CachedState CachedCoreCalls CachedIotaReduction
 CachedPointwise CachedViewMajorPreparation CachedViewIotaPrepared.
Unset Implicit Arguments.
Module CachedViewIota.
Import CachedState CachedPointwise IotaExecution.
Section Reads.
Variables(p q:CachedCoreCalls.CoreFnsI)(a b:SourceIndex.Indexed).
Hypothesis Calls:CachedPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem recursor mode d e:Same(CachedIotaReduction.iotaRecI mode p a d e)(CachedIotaReduction.iotaRecI mode q b d e).
Proof.
 unfold CachedIotaReduction.iotaRecI;destruct(getAppFn e);try apply reflexive.
 rewrite Read;destruct(SourceIndex.find b n)as[ci|];[destruct ci|];try apply reflexive.
 match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;[|apply reflexive].
 apply bind_same;[apply CachedViewMajorPreparation.prepare;assumption|intro major].
 apply CachedViewIotaPrepared.prepared;assumption.
Qed.
End Reads.
End CachedViewIota.
Print Assumptions CachedViewIota.recursor.
