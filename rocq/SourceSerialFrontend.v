(** Finite normal-return serial streaming parses feed the same concrete
    prepared/cached frontend as the checked byte-chunk endpoint. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ExportLocated ExportFastDriver ExportSerialTrace SourceFastFrontend SourcePreludeParse.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSerialFrontend.
Local Opaque ExportLocated.addressSpace ExportFastDriver.parseChunks SourcePreludeParse.declarations.
Definition run mode pins parsed:=SourceFastFrontend.parseResult mode pins SourcePreludeParse.declarations parsed.
Theorem refines mode pins reads parsed:
 ExportSerialTrace.Runs ExportLocated.addressSpace StateD_init[]0 0 reads parsed->
 run mode pins parsed=SourceFastFrontend.run mode pins(ExportSerialTrace.input reads).
Proof.
 intro Run;unfold SourceFastFrontend.run;rewrite SourceFastFrontend.builtin_parsed.
 cbn[SourceFastFrontend.preludeResult].
 pose proof(ExportSerialTrace.initial_result _ reads parsed Run)as Parsed.
 change(ExportFastDriver.parseChunks(ExportSerialTrace.input reads)=parsed)in Parsed.
 rewrite Parsed;reflexivity.
Qed.
Theorem accepted mode pins reads parsed out:
 ExportSerialTrace.Runs ExportLocated.addressSpace StateD_init[]0 0 reads parsed->run mode pins parsed=inr out->
 SourceFastFrontend.run mode pins(ExportSerialTrace.input reads)=inr out.
Proof. intros Run Accepted;rewrite <-(refines mode pins reads parsed Run);assumption. Qed.
End SourceSerialFrontend.
Print Assumptions SourceSerialFrontend.refines.
