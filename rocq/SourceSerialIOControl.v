(** Streaming reads do not manufacture a process exit, even for an
    unbounded input. This is a productive coinductive invariant. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import ExportFastDriver SourceSerialIO SourceIOEffects SourceIOTraceFacts.
Import ListNotations SourceIOEffects SourceIOTraceFacts.
Unset Implicit Arguments.
Module SourceSerialIOControl.
Theorem loop_no_exit width h chunk:forall st carry number total,
 NoExit(SourceSerialIO.loop width h chunk st carry number total).
Proof.
 cofix IH;intros st carry number total;rewrite SourceSerialIO.loop_unfold.
 constructor;intros[error|bytes];[constructor|].
 destruct bytes as[|byte bytes];[constructor|].
 destruct(ExportFastDriver.chunkStep width st carry number total(byte::bytes))as[error|[[[next tail]lineNo]sum]];
 [constructor|apply IH].
Qed.
Theorem file_no_exit width path chunk:NoExit(SourceSerialIO.file width path chunk).
Proof. constructor;intros[error|handle];[constructor|apply loop_no_exit]. Qed.
End SourceSerialIOControl.
Print Assumptions SourceSerialIOControl.file_no_exit.
