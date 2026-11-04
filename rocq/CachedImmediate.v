(** ParsedC's immediate dispatcher and its connection to Installed's
    two-phase driver. All non-general-inductive branches are concrete.
    The recognized general-block installer remains the one explicit
    implementation parameter while that stateful stage is assembled. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall CoreKnot SourceIndex SourcePins NatWfChecks
  CachedState CachedExecutable CachedDeclarationChecks CachedIndexedValues CachedBasisStage CachedQuotientStage
  CachedAxiomStage CachedReduceStage CachedNatDefinitionStage CachedInstallDriver.
Import ListNotations.
Unset Implicit Arguments.
Module CachedImmediate.
Import BlockInstallation CachedState CachedDeclarationChecks.
Module B:=InductiveBlocks.
Local Opaque CoreKnot.CoreKnot.checkFuel.
Definition BlockInstaller:=SourceIndex.Indexed->list ConstantInfo->B.BlockParts->CheckCM SourceIndex.Indexed.
Fixpoint shapelessFormers r fe block:CheckCM unit:=match block with
  |[]=>retC tt|ci::rest=>bindC(match ci with CIInd cv _=>CachedIndexedValues.constant r fe cv|_=>retC tt end)
    (fun _=>shapelessFormers r fe rest)end.
Definition shapeless r fe block:CheckCM SourceIndex.Indexed:=
  bindC(shapelessFormers r fe block)(fun _=>lift(fail Unsupported FormerTelescope)).
Definition inductive r(installBlock:BlockInstaller)fe block np:CheckCM SourceIndex.Indexed:=
  match SourcePins.basisPinHit block with
  |Some kind=>CachedBasisStage.check fe kind
  |None=>bindC(lift(guard(SourcePins.indParamsOk np block)Invalid ParameterMismatch))(fun _=>
    match B.blockParts np block with Some p=>installBlock fe block p|None=>shapeless r fe block end)end.
Definition check mode fuel pins(installBlock:BlockInstaller)fe(d:Declaration):CheckCM SourceIndex.Indexed:=
  let r:=CachedExecutable.knot mode fe fuel in match d with
  |DeclDefn cv value hint=>CachedNatDefinitionStage.check r pins fe cv value hint
  |DeclThm _ _=>lift(fail Internal CoreReductionUnsupported)
  |DeclOpaque cv value=>CachedReduceStage.check r fe cv value
  |DeclAxiom cv=>CachedAxiomStage.check r fe cv
  |DeclBasis kind=>CachedBasisStage.check fe kind
  |DeclInd block np=>inductive r installBlock fe block np
  |DeclQuot kind cv=>CachedQuotientStage.check fe kind cv end.
Definition step mode fuel pins installBlock fe d:=bindC flushC(fun _=>check mode fuel pins installBlock fe d).
Definition declarations mode pins installBlock:=
  CachedInstallDriver.checkDecls(step mode CoreKnot.CoreKnot.checkFuel pins installBlock)mode.
Theorem shapeless_never:forall r fe block s next out,shapeless r fe block s<>ret(next,out).
Proof. intros r fe block s next out h;unfold shapeless in h;apply bind_run in h as[[][post[hh h]]];discriminate. Qed.
Theorem basis_first:forall r installBlock fe block np kind,
  SourcePins.basisPinHit block=Some kind->inductive r installBlock fe block np=CachedBasisStage.check fe kind.
Proof. intros;unfold inductive;rewrite H;reflexivity. Qed.
Theorem invalid_parameters:forall r installBlock fe block np s,
  SourcePins.basisPinHit block=None->SourcePins.indParamsOk np block=false->
  inductive r installBlock fe block np s=fail Invalid ParameterMismatch.
Proof. intros;unfold inductive;rewrite H,H0;reflexivity. Qed.
Theorem flush_before_check:forall mode fuel pins installBlock fe d s,
  step mode fuel pins installBlock fe d s=check mode fuel pins installBlock fe d(flushed s).
Proof. reflexivity. Qed.
End CachedImmediate.
Print Assumptions CachedImmediate.basis_first.
Print Assumptions CachedImmediate.flush_before_check.
