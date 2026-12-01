(** Every value branch of the literal acquisition program agrees with
    packet-consuming commit, including all mismatch and rejection arms. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseCommitProgram SourceDiagnosticPacketCommit
 SourcePins SourceDiagnosticInstallFold SourceDiagnosticComplete CachedInstallDriver.
Unset Implicit Arguments.
Module SourcePromiseCommitProgramFold.
Module P:=SourcePromiseCommitProgram.
Fixpoint evaluate packets(program:P.Program):SourceDiagnosticParallelCommit.SourceDiagnosticParallelCommit.Outcome:=
 match program with
 |P.Return result=>result
 |P.Acquire key next=>evaluate packets(next(match nth_error packets key with Some answer=>answer|None=>None end))end.
Theorem exact mode fuel pins vis packets rest:forall k i c fe pend,
 evaluate packets(P.loop mode fuel pins vis rest k i c fe pend)=
 SourceDiagnosticPacketCommit.loop mode fuel pins vis packets rest k i c fe pend.
Proof.
 induction rest as[|d rest IH];intros k i c fe pend;[reflexivity|].
 cbn[P.loop SourceDiagnosticPacketCommit.loop];destruct(nth_error vis k)as[v|];[|reflexivity].
 destruct(v=?c);[|reflexivity];cbn[evaluate].
 destruct(nth_error packets k)as[[[[key result]good]|]|];try reflexivity.
 destruct(key=?k);[|reflexivity];destruct good.
 - destruct result as[error|[[constants tables]group]];[reflexivity|apply IH].
 - destruct(SourcePins.andPinOk d);[reflexivity|].
   destruct(SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)
    (CachedInstallDriver.mkAccumulator i fe pend)d);reflexivity.
Qed.
End SourcePromiseCommitProgramFold.
