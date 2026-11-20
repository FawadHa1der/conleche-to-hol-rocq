(** Retain checkMain's input declaration-record count from the actual
    parse, before prelude preparation and ground hoisting. No diagnostic
    reparse or environment-constant count is used for the accepted report. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ExportLocated ExportFastDriver CoreKnot SourcePreludeParse SourcePreparation
 SourceFastFrontend SourceDriverPhases SourceDriverFrontend SourceScheduledFrontend SourceParallelPool.
Unset Implicit Arguments.
Module SourceDriverReport.
Local Opaque ExportFastDriver.parseChunks CoreKnot.checkFuel SourcePreludeParse.declarations.
Inductive Report:=ParseFailed(reason:ExportLocated.Failure)|Checked(records:nat)(result:SourceParallelPool.Failure+Env).
Definition erase r:=match r with ParseFailed reason=>inl(SourceScheduledFrontend.ParseFailure reason)
 |Checked _ result=>SourceScheduledFrontend.checkResult result end.
Definition run mode pins chunks missing hash jobs:=
 match SourceFastFrontend.declarationsOf(ExportFastDriver.parseChunks chunks)with
 |inl reason=>Some(ParseFailed reason)
 |inr ds=>option_map(Checked(length ds))(SourceDriverPhases.run mode CoreKnot.checkFuel pins missing
   (SourcePreparation.prepare SourcePreludeParse.declarations ds)hash jobs)end.
Theorem erasure mode pins chunks missing hash jobs:option_map erase(run mode pins chunks missing hash jobs)=
 SourceDriverFrontend.run mode pins chunks missing hash jobs.
Proof.
 unfold run,SourceDriverFrontend.run;destruct(SourceFastFrontend.declarationsOf(ExportFastDriver.parseChunks chunks))as[reason|ds];[reflexivity|].
 destruct(SourceDriverPhases.run mode CoreKnot.checkFuel pins missing(SourcePreparation.prepare SourcePreludeParse.declarations ds)hash jobs);reflexivity.
Qed.
Theorem count mode pins chunks missing hash jobs n result:run mode pins chunks missing hash jobs=Some(Checked n result)->
 exists st,ExportFastDriver.parseChunks chunks=inr st /\ n=length(st_decls st).
Proof.
 unfold run;destruct(ExportFastDriver.parseChunks chunks)as[error|st]eqn:Parsed;[discriminate|].
 cbn[SourceFastFrontend.declarationsOf];destruct(SourceDriverPhases.run mode CoreKnot.checkFuel pins missing
  (SourcePreparation.prepare SourcePreludeParse.declarations(st_decls st))hash jobs);[|discriminate].
 intro Run;inversion Run;subst n;exists st;split;reflexivity.
Qed.
End SourceDriverReport.
Print Assumptions SourceDriverReport.erasure.
Print Assumptions SourceDriverReport.count.
