(** Every immediate declaration branch has one executable query
    program. Native, axiom, basis, quotient and general-inductive checks
    retain the actual source dispatch, diagnostics and successor cache. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax BlockParts BlockInstall SourcePins SourceIndex SourceIndexBelow
 CachedState DisplayName ScanTypes SourceDiagnosticResult SourceDiagnosticState
 SourceDiagnosticComplete SourceDiagnosticImmediate SourceDiagnosticBlockTail
 SourcePromiseState SourcePromiseMappedState SourcePromiseChange SourcePromiseBasisQueries
 SourcePromiseBasisState SourcePromiseThinAxiom SourcePromiseThinNat SourcePromiseThinReduce
 SourcePromiseExecutable SourcePromiseThinInductiveInstall SourcePromiseThinBlockInstall.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourcePromiseImmediate.
Module S:=SourcePromiseState.
Module R:=SourceDiagnosticResult.
Module M:=SourcePromiseMappedState.
Definition body mode fuel pins(d:Declaration):S.CheckCM SourcePromiseChange.Change:=
 let r:=SourcePromiseExecutable.knot mode fuel in match d with
 |DeclAxiom cv=>SourcePromiseChange.constants(SourcePromiseThinAxiom.check r cv)
 |DeclDefn cv value hint=>SourcePromiseChange.constants(SourcePromiseThinNat.check r pins cv value hint)
 |DeclThm cv _=>S.lift(R.fail Internal CoreReductionUnsupported(ScanTypes.bytes("theorem "%string)++
   DisplayName.render(cv_name cv)++ScanTypes.bytes(" reached the ordinary step"%string)))
 |DeclOpaque cv value=>SourcePromiseChange.constants(SourcePromiseThinReduce.check r cv value)
 |DeclBasis kind=>SourcePromiseChange.constants(S.query(SourcePromiseBasisQueries.check[]kind))
 |DeclInd block np=>match SourcePins.basisPinHit block with
   |Some kind=>SourcePromiseChange.constants(S.query(SourcePromiseBasisQueries.check[]kind))
   |None=>SourcePromiseThinInductiveInstall.body mode fuel block np end
 |DeclQuot kind cv=>SourcePromiseChange.constants(S.query(SourcePromiseBasisQueries.quotient[]kind cv))end.
Definition step mode fuel pins d:=S.bind S.flush(fun _=>body mode fuel pins d).
Theorem body_same mode fuel pins fe d:SourceIndexBelow.Below fe->
 M.Mapped SourcePromiseChange.Change SourceIndex.Indexed fe(SourcePromiseChange.realize fe)
 (body mode fuel pins d)(SourceDiagnosticComplete.check mode fuel pins fe d).
Proof.
 intro Below;destruct d;cbn[body SourceDiagnosticComplete.check SourceDiagnosticImmediate.check].
 - apply SourcePromiseChange.constants_same;apply SourcePromiseThinAxiom.check_same;apply SourcePromiseExecutable.knot_related.
 - apply SourcePromiseChange.constants_same;apply SourcePromiseThinNat.check_same;[apply SourcePromiseExecutable.knot_related|exact Below].
 - intro cache;reflexivity.
 - apply SourcePromiseChange.constants_same;apply SourcePromiseThinReduce.check_same;[apply SourcePromiseExecutable.knot_related|exact Below].
 - apply SourcePromiseChange.constants_same;apply SourcePromiseBasisState.check;exact Below.
 - unfold SourceDiagnosticImmediate.inductive;destruct(SourcePins.basisPinHit block).
   + apply SourcePromiseChange.constants_same;apply SourcePromiseBasisState.check;exact Below.
   + unfold SourcePromiseThinInductiveInstall.body;apply M.bind_same;[apply S.lift_same|intro].
     destruct(InductiveBlocks.blockParts numParams block).
     * apply SourcePromiseThinBlockInstall.same;exact Below.
     * apply SourcePromiseThinInductiveInstall.shapeless_same;apply SourcePromiseExecutable.knot_related.
 - apply SourcePromiseChange.constants_same;apply SourcePromiseBasisState.quotient;exact Below.
Qed.
Theorem same mode fuel pins fe d:SourceIndexBelow.Below fe->
 M.Mapped SourcePromiseChange.Change SourceIndex.Indexed fe(SourcePromiseChange.realize fe)
 (step mode fuel pins d)(SourceDiagnosticComplete.step mode fuel pins fe d).
Proof.
 intro Below;unfold step,SourceDiagnosticComplete.step;apply M.bind_same;
 [apply S.flush_same|intro;apply body_same;exact Below].
Qed.
End SourcePromiseImmediate.
