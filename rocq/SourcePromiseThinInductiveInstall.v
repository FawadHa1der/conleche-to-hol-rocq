(** Complete non-native inductive declaration dispatch. Basis matches
    stay in their existing branch; actual parameter guards and shapeless
    former checks precede the complete general installer as in source. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax BlockParts BlockInstall NatWfChecks SourcePins SourceIndex SourceIndexBelow
 SourceDiagnosticImmediate SourceDiagnosticComplete SourceDiagnosticValueInstall SourceDiagnosticState SourceDiagnosticResult
 SourcePromiseState SourcePromiseCore SourcePromiseExecutable SourcePromiseDeclarationValues SourcePromiseMappedState
 SourcePromiseThinBlockInstall DisplayName ScanTypes.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourcePromiseThinInductiveInstall.
Module S:=SourcePromiseState.
Module M:=SourcePromiseMappedState.
Module B:=InductiveBlocks.
Fixpoint shapelessFormers r block:S.CheckCM unit:=match block with
 |[]=>S.ret tt|ci::rest=>S.bind(match ci with CIInd cv _=>SourcePromiseDeclarationValues.constant r cv|_=>S.ret tt end)
 (fun _=>shapelessFormers r rest)end.
Definition shapeless r block:S.CheckCM SourcePromiseThinBlockInstall.Change:=
 S.bind(shapelessFormers r block)(fun _=>S.lift(SourceDiagnosticResult.fail Unsupported FormerTelescope
 (ScanTypes.bytes("inductive block "%string)++DisplayName.render(match block with []=>NAnon|ci::_=>ci_name ci end)++
 ScanTypes.bytes(": shape not recognised"%string)))).
Definition body mode fuel block np:S.CheckCM SourcePromiseThinBlockInstall.Change:=
 S.bind(S.lift(SourceDiagnosticResult.guard(SourcePins.indParamsOk np block)Invalid ParameterMismatch(ScanTypes.bytes("number of parameters mismatch"%string))))(fun _=>
 match B.blockParts np block with Some p=>SourcePromiseThinBlockInstall.check mode fuel block p
 |None=>shapeless(SourcePromiseExecutable.knot mode fuel)block end).
Definition program mode fuel(pins:list NatWfChecks.PinSet)d:option(S.CheckCM SourcePromiseThinBlockInstall.Change):=match d with
 |DeclInd block np=>match SourcePins.basisPinHit block with Some _=>None|None=>Some(S.bind S.flush(fun _=>body mode fuel block np))end
 |_=>None end.
Theorem formers_same fe r q block:SourcePromiseCore.Related fe r q->S.Same fe(shapelessFormers r block)(SourceDiagnosticImmediate.shapelessFormers q fe block).
Proof.
 intro Same;induction block as[|ci rest IH];[apply S.ret_same|].
 cbn[shapelessFormers SourceDiagnosticImmediate.shapelessFormers];apply S.bind_same.
 - destruct ci;try apply S.ret_same;apply SourcePromiseDeclarationValues.constant_same;exact Same.
 - intro;exact IH.
Qed.
Theorem shapeless_same fe r q block:SourcePromiseCore.Related fe r q->
 M.Mapped SourcePromiseThinBlockInstall.Change SourceIndex.Indexed fe(SourcePromiseThinBlockInstall.realize fe)
 (shapeless r block)(SourceDiagnosticImmediate.shapeless q fe block).
Proof.
 intro Same;unfold shapeless,SourceDiagnosticImmediate.shapeless.
 apply M.bind_same;[apply formers_same;exact Same|intros ignored cache;reflexivity].
Qed.
Theorem selected mode fuel pins fe d check:program mode fuel pins d=Some check->
 SourceDiagnosticValueInstall.valueStep fe d=None /\
 (SourceIndexBelow.Below fe->M.Mapped SourcePromiseThinBlockInstall.Change SourceIndex.Indexed fe(SourcePromiseThinBlockInstall.realize fe)
 check(SourceDiagnosticComplete.step mode fuel pins fe d)).
Proof.
 unfold program;destruct d;try discriminate.
 destruct(SourcePins.basisPinHit block)eqn:Native;[discriminate|].
 intro Selected;injection Selected;intro Equal;subst check;split;[reflexivity|intro Below].
 unfold SourceDiagnosticComplete.step,SourceDiagnosticComplete.check,SourceDiagnosticImmediate.check.
 apply M.bind_same;[apply S.flush_same|intro].
 unfold body,SourceDiagnosticImmediate.inductive;rewrite Native.
 apply M.bind_same;[apply S.lift_same|intro].
 destruct(B.blockParts numParams block);[apply SourcePromiseThinBlockInstall.same;exact Below|apply shapeless_same;apply SourcePromiseExecutable.knot_related].
Qed.
End SourcePromiseThinInductiveInstall.
