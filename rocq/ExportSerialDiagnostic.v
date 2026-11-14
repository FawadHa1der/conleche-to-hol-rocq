(** Concrete pure String output for an actual serial streaming parse failure. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ExportLocated ExportFastDriver ExportSerialTrace ExportByteDiagnostic StringStorage.
Import ListNotations.
Unset Implicit Arguments.
Module ExportSerialDiagnostic.
Theorem failure reads reason:Forall(fun c=>c<256)(concatBytes reads)->
 ExportSerialTrace.Runs ExportLocated.addressSpace StateD_init[]0 0 reads(inl reason)->
 exists bytes,ExportByteDiagnostic.show reason=Some bytes/\StringStorage.Valid bytes.
Proof.
 intros Bytes Run.
 pose proof(ExportSerialTrace.initial_result _ reads(inl reason)Run)as Parsed.
 change(ExportFastDriver.parseChunks(ExportSerialTrace.input reads)=inl reason)in Parsed.
 destruct(ExportByteDiagnostic.failure_output _ reason(ExportSerialTrace.input_bounded reads Bytes)Parsed)
 as[diagnostic[body[output[Render[Message[Show[Body[Output[BodyValid[OutputValid Rest]]]]]]]]]].
 exists output;auto.
Qed.
End ExportSerialDiagnostic.
Print Assumptions ExportSerialDiagnostic.failure.
