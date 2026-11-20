(** The serial process's observed successful terminal exit constructs the
    primitive foundation for its actual prepared parser result. Primitive
    set laws and the already documented metatheory remain explicit. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Frontend Denotes Semantics EnvExtend HoleAcc NatWfChecks
 ExportFastDriver ExportSerialTrace SourcePreludeParse SourcePreparation SourceCapableFoundation SourceDiagnosticFoundation
 SourceSerialProcess SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceSerialProcessFoundation.
Local Opaque SourceSerialProcess.main ExportFastDriver.parseChunks.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted path stride noMark events:
 Runs(SourceSerialProcess.main mode pins path stride noMark)events(Halted 0)->
 exists reads st env,ExportFastDriver.parseChunks(ExportSerialTrace.input reads)=inr st /\
 SourceDiagnosticComplete.SourceDiagnosticComplete.declarations mode pins
 (SourcePreparation.declarations(SourcePreparation.prepareD SourcePreludeParse.declarations(st_decls st)))=inr env /\
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intro Run;destruct(SourceSerialProcess.accepted mode pins path stride noMark events Run)
 as[body[reply[t0[h[reads[suffix[st[env[Trace[Body[Bytes[Parsed Checked]]]]]]]]]]]].
 exists reads,st,env;split;[exact Parsed|split;[exact Checked|split]].
 - exact(SourceDiagnosticFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta _ env Checked).
 - intro ci;exact(SourceDiagnosticFoundation.no_false_constant C M H mode pins verified OccChoice TupleExt TreeMeta _ env ci Checked).
Qed.
End Foundation.
End SourceSerialProcessFoundation.
Print Assumptions SourceSerialProcessFoundation.accepted.
