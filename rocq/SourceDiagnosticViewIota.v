(** Full recursor reduction equality at pointwise equal views/callbacks. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SourceIndex IotaExecution SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticHeadReduction
 SourceDiagnosticPointwise SourceDiagnosticViewMajorPreparation SourceDiagnosticViewIotaPrepared.
Unset Implicit Arguments.
Module SourceDiagnosticViewIota.
Import SourceDiagnosticState SourceDiagnosticPointwise IotaExecution.
Section Reads.
Variables(p q:SourceDiagnosticCore.CoreFns)(a b:SourceIndex.Indexed).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem recursor mode d e:Same(SourceDiagnosticHeadReduction.iotaRecI mode p a d e)(SourceDiagnosticHeadReduction.iotaRecI mode q b d e).
Proof.
 unfold SourceDiagnosticHeadReduction.iotaRecI;destruct(getAppFn e);try apply reflexive.
 rewrite Read;destruct(SourceIndex.find b n)as[ci|];[destruct ci|];try apply reflexive.
 match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;[|apply reflexive].
 apply bind_same;[apply SourceDiagnosticViewMajorPreparation.prepare;assumption|intro major].
 apply SourceDiagnosticViewIotaPrepared.prepared;assumption.
Qed.
End Reads.
End SourceDiagnosticViewIota.
Print Assumptions SourceDiagnosticViewIota.recursor.
