(** Bind the executable serial CLI to exactly the committed upstream Nat
    pin variants. Help remains distinct from accepted input; trusted mode
    remains outside the verified foundation theorem. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Frontend Denotes Semantics EnvExtend HoleAcc
 ExportFastDriver ExportSerialTrace SourcePreludeParse SourcePreparation SourceNatPins SourceCliArgs SourceCliSerialIO
 SourceSerialCheckMainIO SourceCapableFoundation SourceDiagnosticFoundation SourceDiagnosticComplete SourceIOMain SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourcePinnedSerialProcess.
Module A:=SourceCliArgs.
Local Opaque SourceNatPins.pinSets SourceCliSerialIO.select SourceSerialCheckMainIO.run
 ExportFastDriver.parseChunks SourceDiagnosticComplete.declarations.
Definition select argv hardware:=SourceCliSerialIO.select SourceNatPins.pinSets argv hardware.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted argv hardware program events:
 select argv hardware=Some program->Runs(SourceIOMain.main program)events(Halted 0)->
 A.dispatch argv hardware=A.Help \/ exists file mode stride mark reads st env,
 A.dispatch argv hardware=A.Check file mode stride 1 mark /\
 ExportFastDriver.parseChunks(ExportSerialTrace.input reads)=inr st /\
 SourceDiagnosticComplete.declarations mode SourceNatPins.pinSets
 (SourcePreparation.declarations(SourcePreparation.prepareD SourcePreludeParse.declarations(st_decls st)))=inr env /\
 (verifiedChecks mode=true->
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False)).
Proof.
 intros Selected Run;destruct(SourceCliSerialIO.accepted SourceNatPins.pinSets argv hardware program events Selected Run)
 as[Help|[file[mode[stride[mark[bodyTrace[reply[Dispatch[Events Body]]]]]]]]];[left;exact Help|].
 destruct(SourceSerialCheckMainIO.accepted mode SourceNatPins.pinSets file stride mark bodyTrace Body)
 as[t0[h[reads[suffix[st[env[Trace[Bytes[Parsed Checked]]]]]]]]].
 right;exists file,mode,stride,mark,reads,st,env.
 split;[exact Dispatch|split;[exact Parsed|split;[exact Checked|]]].
 intro Verified;split.
 - exact(SourceDiagnosticFoundation.accepted C M H mode SourceNatPins.pinSets Verified OccChoice TupleExt TreeMeta _ env Checked).
 - intro ci;exact(SourceDiagnosticFoundation.no_false_constant C M H mode SourceNatPins.pinSets Verified OccChoice TupleExt TreeMeta _ env ci Checked).
Qed.
End Foundation.
End SourcePinnedSerialProcess.
Print Assumptions SourcePinnedSerialProcess.accepted.
