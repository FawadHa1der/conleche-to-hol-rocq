(** Accepted CLI reporting, file provenance and the constructed foundation
    share the same checked result. The observed file chunks remain the IO
    boundary; native acquisition and output delivery are not assumed here. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend Frontend
 SourceCliReport SourceDriverReport SourceCliRun SourceCliFileSelection SourceCompleteCli SourceAcceptedOutput ExportFastDriver
 HoleAcc NatWfChecks SourceIndex CachedExecutable CachedSound.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCompleteCliReport.
Local Opaque SourceCliReport.run SourceCliRun.run.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable pins:list NatWfChecks.NatWfChecks.PinSet.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted argv hardware inputs missing hash file stride jobs mark n out:
 SourceCliReport.run argv hardware pins inputs missing hash=
 Some(SourceCliReport.Checked file ModeVerified stride jobs mark(SourceDriverReport.Checked n(inr out)))->
 In file argv /\ inhabited(Model out) /\ exists st,
 ExportFastDriver.parseChunks(inputs file)=inr st /\ n=length(st_decls st) /\
 SourceCliReport.acceptedStdout(SourceCliReport.Checked file ModeVerified stride jobs mark(SourceDriverReport.Checked n(inr out)))=
 Some(SourceAcceptedOutput.line ModeVerified(length(st_decls st))).
Proof.
 intro Run;pose proof(SourceCliReport.accepted argv hardware pins inputs missing hash file ModeVerified stride jobs mark n out Run)as Accepted.
 destruct(SourceCliRun.selected argv hardware pins inputs missing hash file ModeVerified stride jobs mark(inr out)Accepted)as[Dispatch _].
 split;[eapply SourceCliFileSelection.selected;exact Dispatch|].
 split;[exact(SourceCompleteCli.model_exists C M H pins OccChoice TupleExt TreeMeta argv hardware inputs missing hash file stride jobs mark out Accepted)|].
 destruct(SourceCliReport.count argv hardware pins inputs missing hash file ModeVerified stride jobs mark n out Run)as[st[Parsed Count]].
 exists st;split;[exact Parsed|split;[exact Count|subst n;reflexivity]].
Qed.
Theorem no_false_constant argv hardware inputs missing hash file stride jobs mark n out ci:
 SourceCliReport.run argv hardware pins inputs missing hash=
 Some(SourceCliReport.Checked file ModeVerified stride jobs mark(SourceDriverReport.Checked n(inr out)))->
 In ci(env_consts out)->cv_type(toConstantVal ci)=EConst falseName[]->False.
Proof.
 intro Run;apply(SourceCompleteCli.no_false_constant C M H pins OccChoice TupleExt TreeMeta argv hardware inputs missing hash file stride jobs mark out ci).
 eapply SourceCliReport.accepted;exact Run.
Qed.
Theorem checker argv hardware inputs missing hash file stride jobs mark n out:
 SourceCliReport.run argv hardware pins inputs missing hash=
 Some(SourceCliReport.Checked file ModeVerified stride jobs mark(SourceDriverReport.Checked n(inr out)))->
 exists model:EnvModel out,forall phi mode fuel,verifiedChecks mode=true->
 CachedSound.Sound out model phi mode(CachedExecutable.knot mode(SourceIndex.make out)fuel).
Proof.
 intro Run;apply(SourceCompleteCli.checker C M H pins OccChoice TupleExt TreeMeta argv hardware inputs missing hash file stride jobs mark out).
 eapply SourceCliReport.accepted;exact Run.
Qed.
End Foundation.
End SourceCompleteCliReport.
Print Assumptions SourceCompleteCliReport.accepted.
Print Assumptions SourceCompleteCliReport.no_false_constant.
Print Assumptions SourceCompleteCliReport.checker.
