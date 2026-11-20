(** Exact immediate dispatch, including basis-first inductive selection,
    rejected shapeless formers and ordinary-step errors. Only the general
    block installer is parameterized; all other branches use the constructed
    recursive core and their actual source diagnostic checks. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax BlockParts BlockInstall CoreKnot SourceIndex SourcePins CachedImmediate
 DisplayName ScanTypes SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticCore
 SourceDiagnosticExecutable SourceDiagnosticValues SourceDiagnosticDeclarationValues
 SourceDiagnosticBasis SourceDiagnosticAxiom SourceDiagnosticReduce SourceDiagnosticNat.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourceDiagnosticImmediate.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module B:=InductiveBlocks.
Local Opaque CoreKnot.checkFuel.
Definition BlockInstaller:=SourceIndex.Indexed->list ConstantInfo->B.BlockParts->S.CheckCM SourceIndex.Indexed.
Definition eraseBlock(install:BlockInstaller):CachedImmediate.BlockInstaller:=fun fe block p=>S.erase(install fe block p).
Fixpoint shapelessFormers r fe block:S.CheckCM unit:=match block with
 |[]=>S.ret tt|ci::rest=>S.bind(match ci with CIInd cv _=>SourceDiagnosticDeclarationValues.constant r fe cv|_=>S.ret tt end)
 (fun _=>shapelessFormers r fe rest)end.
Definition shapeless r fe block:S.CheckCM SourceIndex.Indexed:=
 S.bind(shapelessFormers r fe block)(fun _=>S.lift(R.fail Unsupported FormerTelescope
 (ScanTypes.bytes("inductive block "%string)++DisplayName.render(match block with []=>NAnon|ci::_=>ci_name ci end)++
 ScanTypes.bytes(": shape not recognised"%string)))).
Definition inductive r(install:BlockInstaller)fe block np:=match SourcePins.basisPinHit block with
 |Some kind=>SourceDiagnosticBasis.check fe kind
 |None=>S.bind(S.lift(R.guard(SourcePins.indParamsOk np block)Invalid ParameterMismatch
 (ScanTypes.bytes("number of parameters mismatch"%string))))(fun _=>
 match B.blockParts np block with Some p=>install fe block p|None=>shapeless r fe block end)end.
Definition check mode fuel pins(install:BlockInstaller)fe(d:Declaration):=
 let r:=SourceDiagnosticExecutable.knot mode fe fuel in match d with
 |DeclDefn cv value hint=>SourceDiagnosticNat.check r pins fe cv value hint
 |DeclThm cv _=>S.lift(R.fail Internal CoreReductionUnsupported(ScanTypes.bytes("theorem "%string)++DisplayName.render(cv_name cv)++ScanTypes.bytes(" reached the ordinary step"%string)))
 |DeclOpaque cv value=>SourceDiagnosticReduce.check r fe cv value
 |DeclAxiom cv=>SourceDiagnosticAxiom.check r fe cv
 |DeclBasis kind=>SourceDiagnosticBasis.check fe kind
 |DeclInd block np=>inductive r install fe block np
 |DeclQuot kind cv=>SourceDiagnosticBasis.quotient fe kind cv end.
Definition step mode fuel pins install fe d:=S.bind S.flush(fun _=>check mode fuel pins install fe d).
Theorem shapelessFormers_refine r q fe block:C.Related r q->
 S.Refines(shapelessFormers r fe block)(CachedImmediate.shapelessFormers q fe block).
Proof.
 intro Same;induction block as[|ci rest IH];[apply S.ret_refines|].
 cbn[shapelessFormers CachedImmediate.shapelessFormers];apply S.bind_refines;
 [destruct ci;try apply S.ret_refines;apply SourceDiagnosticDeclarationValues.constant_refines;exact Same|intro;exact IH].
Qed.
Theorem shapeless_refines r q fe block:C.Related r q->S.Refines(shapeless r fe block)(CachedImmediate.shapeless q fe block).
Proof.
 intro Same;unfold shapeless,CachedImmediate.shapeless;apply S.bind_refines;[apply shapelessFormers_refine;exact Same|intros u s;reflexivity].
Qed.
Theorem inductive_refines r q install fe block np:C.Related r q->
 S.Refines(inductive r install fe block np)(CachedImmediate.inductive q(eraseBlock install)fe block np).
Proof.
 intro Same;unfold inductive,CachedImmediate.inductive;destruct(SourcePins.basisPinHit block);[apply SourceDiagnosticBasis.check_refines|].
 apply S.bind_refines;[apply SourceDiagnosticValues.lift_same;apply R.erase_guard|intro].
 destruct(B.blockParts np block);[intro s;reflexivity|apply shapeless_refines;exact Same].
Qed.
Theorem check_refines mode fuel pins install fe d:
 S.Refines(check mode fuel pins install fe d)(CachedImmediate.check mode fuel pins(eraseBlock install)fe d).
Proof.
 pose proof(SourceDiagnosticExecutable.knot_related fuel mode fe)as Same.
 destruct d;cbn[check CachedImmediate.check];
 first[apply SourceDiagnosticNat.check_refines;exact Same
 |apply SourceDiagnosticReduce.check_refines;exact Same
 |apply SourceDiagnosticAxiom.check_refines;exact Same
 |apply SourceDiagnosticBasis.check_refines
 |apply inductive_refines;exact Same
 |apply SourceDiagnosticBasis.quotient_refines
 |intro s;reflexivity].
Qed.
Theorem step_refines mode fuel pins install fe d:
 S.Refines(step mode fuel pins install fe d)(CachedImmediate.step mode fuel pins(eraseBlock install)fe d).
Proof.
 unfold step,CachedImmediate.step;apply S.bind_refines;[apply S.flush_refines|intro;apply check_refines].
Qed.
End SourceDiagnosticImmediate.
Print Assumptions SourceDiagnosticImmediate.check_refines.
Print Assumptions SourceDiagnosticImmediate.step_refines.
