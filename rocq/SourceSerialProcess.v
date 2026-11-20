(** Terminal process exit zero is traced through successful setup, actual
    serial checkMain, post-body flushes and best-effort drain. No body can
    exit early or wrap a nonzero status to zero through UInt8 conversion. *)
From Stdlib Require Import Lists.List micromega.Lia.
From ConLeche Require Import Syntax Frontend ExportFastDriver ExportSerialTrace SourcePreludeParse SourcePreparation
 SourceDiagnosticComplete SourceSerialIO SourceSerialCheckMainIO SourceIOMain SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceSerialProcess.
Local Opaque SourceSerialCheckMainIO.run SourceDiagnosticComplete.declarations ExportFastDriver.parseChunks.
Definition main mode pins path stride noMark:=SourceIOMain.main(SourceSerialCheckMainIO.run mode pins path stride noMark).
Theorem accepted mode pins path stride noMark events:
 Runs(main mode pins path stride noMark)events(Halted 0)->
 exists bodyTrace reply t0 h reads suffix st env,
 events=SourceIOMain.trace bodyTrace reply /\
 bodyTrace=Response MonoMs(inr t0)::
 ((Response(OpenRead path)(inr h)::SourceSerialIO.trace h SourceSerialCheckMainIO.chunkSize reads)++suffix) /\
 Forall(fun bytes=>length bytes<=SourceSerialCheckMainIO.chunkSize /\ Forall(fun b=>b<256)bytes)reads /\
 ExportFastDriver.parseChunks(ExportSerialTrace.input reads)=inr st /\
 SourceDiagnosticComplete.declarations mode pins
 (SourcePreparation.declarations(SourcePreparation.prepareD SourcePreludeParse.declarations(st_decls st)))=inr env.
Proof.
 intro Run;destruct(SourceIOMain.accepted _ events(SourceSerialCheckMainIO.no_exit mode pins path stride noMark))
 as[bodyTrace[reply[Body Events]]];[intros trace code Checked;pose proof(SourceSerialCheckMainIO.code_range mode pins path stride noMark trace code Checked);lia|exact Run|].
 destruct(SourceSerialCheckMainIO.accepted mode pins path stride noMark bodyTrace Body)
 as[t0[h[reads[suffix[st[env[Trace[Bytes[Parsed Checked]]]]]]]]].
 exists bodyTrace,reply,t0,h,reads,suffix,st,env;repeat split;assumption.
Qed.
End SourceSerialProcess.
Print Assumptions SourceSerialProcess.accepted.
