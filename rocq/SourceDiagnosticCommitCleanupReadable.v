(** In both source branches all slots are readable after cleanup:
    successful commit resolved them itself, and an error resolves the
    remaining slots empty without replacing existing publications. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDiagnosticCommitCleanup SourceDiagnosticSelfCommitState
 SourceDiagnosticSelfCommitSettled SourceDiagnosticPromiseFrames SourceDiagnosticPromiseView SourceDiagnosticParallelCommit.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticCommitCleanupReadable.
Module C:=SourceDiagnosticCommitCleanup.
Module S:=SourceDiagnosticSelfCommitState.
Module O:=SourceDiagnosticParallelCommit.
Module V:=SourceDiagnosticPromiseView.
Theorem readable mode fuel pins ds hash parts owner states refs verdict:0<parts->
 C.run mode fuel pins ds hash parts owner=Some(states,refs,verdict)->
 Forall(fun state=>exists value,V.read state=Some value)states.
Proof.
 intros Parts;unfold C.run;destruct(S.run mode fuel pins ds hash parts owner)as[[[before stored]out]|]eqn:Run;[|discriminate].
 assert(Ready:SourceDiagnosticPromiseFrames.Ready before).
 {eapply S.preserves;[apply SourceDiagnosticPromiseFrames.initial|exact Run]. }
 destruct out as[[error|installed]|k i why].
 - destruct(C.cleanup_complete owner(O.Verdict(inl error))before Ready)as[next[Clean[Valid[Readable Related]]]].
   rewrite Clean;intro Result;injection Result as Equal _ _;subst states;apply Readable;reflexivity.
 - unfold C.cleanup;cbn[C.needs];intro Result;injection Result as Equal _ _;subst states.
   exact(SourceDiagnosticSelfCommitSettled.readable mode fuel pins ds hash parts owner before stored installed Parts Run).
 - destruct(C.cleanup_complete owner(O.Mispredicted k i why)before Ready)as[next[Clean[Valid[Readable Related]]]].
   rewrite Clean;intro Result;injection Result as Equal _ _;subst states;apply Readable;reflexivity.
Qed.
End SourceDiagnosticCommitCleanupReadable.
Print Assumptions SourceDiagnosticCommitCleanupReadable.readable.
