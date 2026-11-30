(** Split the actual final record exchange from its invocation and any
    preceding owner releases, retaining the complete execution prefix. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallPublicationControl.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallPublicationSplit.
Section Payload.
Context(V:Type).
Theorem last s prefix event out:SourceInstallPublicationControl.Runs V s(prefix++[event])out->exists mid,
 SourceInstallPublicationControl.Runs V s prefix mid /\ SourceInstallPublicationControl.Step V mid event out.
Proof.
 revert s;induction prefix as[|head prefix IH];intros s Run;cbn in Run.
 - inversion Run as[|start ev mid rest final First Tail];subst;inversion Tail;subst;exists s;split;[constructor|exact First].
 - inversion Run as[|start ev mid rest final First Tail];subst;destruct(IH mid Tail)as[last[Prefix Last]].
   exists last;split;[eapply SourceInstallPublicationControl.more;[exact First|exact Prefix]|exact Last].
Qed.
End Payload.
End SourceInstallPublicationSplit.
Print Assumptions SourceInstallPublicationSplit.last.
