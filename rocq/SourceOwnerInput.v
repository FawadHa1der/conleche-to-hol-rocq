(** Exact coordinator input chunks reach the prepared cached-checker frontend.
    This strengthens the source existential ParseOutcome contract. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ExportLocated ExportFastDriver ExportStreamEquiv ExportFastGuard ExportRoundsGlobal
 ExportOwnerStreamInput SourceOwnerFrontend SourceFastFrontend.
Import ListNotations.
Unset Implicit Arguments.
Module SourceOwnerInput.
Local Opaque ExportLocated.addressSpace ExportFastDriver.parseChunks SourceFastFrontend.run SourceOwnerFrontend.run.
Theorem refines defaults mode pins bs input parsed:
 ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs input parsed->
 SourceOwnerFrontend.run mode pins parsed=SourceFastFrontend.run mode pins input.
Proof.
 intro Run;apply SourceOwnerFrontend.refines.
 exact(ExportOwnerStreamInput.initial defaults ExportLocated.addressSpace bs input parsed Run).
Qed.
Theorem accepted defaults mode pins bs input parsed out:
 ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs input parsed->
 SourceOwnerFrontend.run mode pins parsed=inr out->SourceFastFrontend.run mode pins input=inr out.
Proof. intros Run Accepted;rewrite<-(refines defaults mode pins bs input parsed Run);exact Accepted. Qed.
Theorem bounded defaults mode pins bs input parsed out:
 ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs input parsed->
 SourceOwnerFrontend.run mode pins parsed=inr out->length(concatBytes input)<ExportLocated.addressSpace.
Proof.
 intros Run Accepted;exact(proj1(SourceFastFrontend.accepted mode pins input out(accepted defaults mode pins bs input parsed out Run Accepted))).
Qed.
End SourceOwnerInput.
Print Assumptions SourceOwnerInput.refines.
Print Assumptions SourceOwnerInput.bounded.
