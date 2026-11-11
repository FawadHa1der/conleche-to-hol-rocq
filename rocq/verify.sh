#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

# ---------------------------------------------------------------------------
# 1. Toolchain Discovery (Standard PATH / opam first, local brew_env fallback)
# ---------------------------------------------------------------------------
if ! command -v coqc >/dev/null 2>&1 || ! command -v coqchk >/dev/null 2>&1; then
  if command -v opam >/dev/null 2>&1 && opam env >/dev/null 2>&1; then
    eval "$(opam env)"
  fi
fi

LOCAL_PREFIX="$HOME/local"
if [ ! -d "$LOCAL_PREFIX/brew_prefix" ] && [ -d "$HOME/.gemini/users/user1/local/brew_prefix" ]; then
  LOCAL_PREFIX="$HOME/.gemini/users/user1/local"
fi
BREW_ENV="/tmp/brew_env"
if [ ! -d "$BREW_ENV" ] && [ -d "$LOCAL_PREFIX/brew_prefix" ]; then
  BREW_ENV="$LOCAL_PREFIX/brew_prefix"
fi

if [ -d "$BREW_ENV/bin" ]; then
  export PATH="$BREW_ENV/bin:/opt/homebrew/bin:$PATH"
fi

if [ -d "$BREW_ENV/lib/ocaml/coq" ]; then
  export ROCQLIB="${ROCQLIB:-$BREW_ENV/lib/ocaml/coq}"
  export COQLIB="${COQLIB:-$BREW_ENV/lib/ocaml/coq}"
  export OCAMLLIB="${OCAMLLIB:-$BREW_ENV/opt/ocaml/lib/ocaml}"
  export CAML_LD_LIBRARY_PATH="${CAML_LD_LIBRARY_PATH:-$BREW_ENV/opt/ocaml/lib/ocaml/stublibs:$BREW_ENV/lib/ocaml/stublibs:$BREW_ENV/lib/ocaml/zarith}"
  if [ ! -f "/tmp/findlib.conf" ]; then
    cat << EOF > /tmp/findlib.conf
path="$BREW_ENV/lib/ocaml:$BREW_ENV/opt/ocaml/lib/ocaml"
destdir="$BREW_ENV/lib/ocaml"
EOF
  fi
  export OCAMLFIND_CONF="${OCAMLFIND_CONF:-/tmp/findlib.conf}"
fi

if ! command -v coqc >/dev/null 2>&1 || ! command -v coqchk >/dev/null 2>&1; then
  echo "ERROR: 'coqc' and/or 'coqchk' not found on PATH." >&2
  echo "Install Rocq / Coq (>= 8.18 / 9.x) via opam or Homebrew:" >&2
  echo "  opam install coq" >&2
  exit 1
fi

BUILD_DIR="$(mktemp -d)"
if [ "${ROCQ_KEEP_BUILD:-0}" = 1 ]; then
  echo "Retaining fresh Rocq build at $BUILD_DIR"
else
  trap 'rm -rf "$BUILD_DIR"' EXIT
fi
cp "$SCRIPT_DIR/"*.v "$BUILD_DIR/"
cd "$BUILD_DIR"
echo "Compiling Rocq (Coq) port of ConLeche and executable test suite..."
coqc -R . ConLeche Primitive.v
coqc -R . ConLeche SetTheory.v
coqc -R . ConLeche CoreBridge.v
coqc -R . ConLeche ProjectionPoint.v
coqc -R . ConLeche Family.v
coqc -R . ConLeche Tuple.v
coqc -R . ConLeche Sigma.v
coqc -R . ConLeche GraphRec.v
coqc -R . ConLeche Omega.v
coqc -R . ConLeche NatModel.v
coqc -R . ConLeche TaggedSum.v
coqc -R . ConLeche Access.v
coqc -R . ConLeche AccessReadings.v
coqc -R . ConLeche AccessNested.v
coqc -R . ConLeche AccessGroups.v
coqc -R . ConLeche AccessParamGroup.v
coqc -R . ConLeche Quotient.v
coqc -R . ConLeche EqModel.v
coqc -R . ConLeche Syntax.v
coqc -R . ConLeche SyntaxEquality.v
coqc -R . ConLeche LevelCompare.v
coqc -R . ConLeche LevelCompareTests.v
coqc -R . ConLeche BlockParts.v
coqc -R . ConLeche CoreLiteralGuards.v
coqc -R . ConLeche BlockInstall.v
coqc -R . ConLeche BlockPositivity.v
coqc -R . ConLeche BlockRecursor.v
coqc -R . ConLeche BlockRecCheck.v
coqc -R . ConLeche BlockTail.v
coqc -R . ConLeche BlockRecursorFacts.v
coqc -R . ConLeche OpenSyntaxFacts.v
coqc -R . ConLeche BasisSyntax.v
coqc -R . ConLeche CoreLiterals.v
coqc -R . ConLeche IotaExecution.v
coqc -R . ConLeche IotaRunFacts.v
coqc -R . ConLeche MajorPreparation.v
coqc -R . ConLeche SourceFrame.v
coqc -R . ConLeche CoreNative.v
coqc -R . ConLeche CoreReduction.v
coqc -R . ConLeche ListInstantiation.v
coqc -R . ConLeche CoreInference.v
coqc -R . ConLeche PropRead.v
coqc -R . ConLeche CoreCertificates.v
coqc -R . ConLeche CoreDefEq.v
coqc -R . ConLeche CoreKnot.v
coqc -R . ConLeche CoreRigid.v
coqc -R . ConLeche Denotes.v
coqc -R . ConLeche Semantics.v
coqc -R . ConLeche SpineModel.v
coqc -R . ConLeche RecursorTransfer.v
coqc -R . ConLeche PlainRule.v
coqc -R . ConLeche BuiltinInterpretation.v
coqc -R . ConLeche Kernel.v
coqc -R . ConLeche LiteralSound.v
coqc -R . ConLeche OpenTyping.v
coqc -R . ConLeche SourceContext.v
coqc -R . ConLeche IOGrade.v
coqc -R . ConLeche IOSubstitution.v
coqc -R . ConLeche SourceClaims.v
coqc -R . ConLeche SourceIO.v
coqc -R . ConLeche SourceReduction.v
coqc -R . ConLeche SourceFull.v
coqc -R . ConLeche SourceIOPi.v
coqc -R . ConLeche SourceConstants.v
coqc -R . ConLeche SourcePropPoint.v
coqc -R . ConLeche SourceDefEq.v
coqc -R . ConLeche SourceLambda.v
coqc -R . ConLeche SourceQuick.v
coqc -R . ConLeche SourcePropExecution.v
coqc -R . ConLeche SourceBinder.v
coqc -R . ConLeche SourceEta.v
coqc -R . ConLeche SourceProjection.v
coqc -R . ConLeche SourceWhnf.v
coqc -R . ConLeche SourceDelta.v
coqc -R . ConLeche SourceLiteral.v
coqc -R . ConLeche SourceStuck.v
coqc -R . ConLeche SourceCompare.v
coqc -R . ConLeche SourceInfer.v
coqc -R . ConLeche SourceInferIO.v
coqc -R . ConLeche SourceOffset.v
coqc -R . ConLeche SourceDeclaration.v
coqc -R . ConLeche SourceArgument.v
coqc -R . ConLeche SourceNative.v
coqc -R . ConLeche NatOperationChecks.v
coqc -R . ConLeche NatRecurrenceValues.v
coqc -R . ConLeche NatOperationTyping.v
coqc -R . ConLeche SourceCertificates.v
coqc -R . ConLeche SourceKnot.v
coqc -R . ConLeche SourceServices.v
coqc -R . ConLeche HoleMono.v
coqc -R . ConLeche TupleTower.v
coqc -R . ConLeche IndexedCtor.v
coqc -R . ConLeche IndexedCtorAccess.v
coqc -R . ConLeche HoleAcc.v
coqc -R . ConLeche TeleAcc.v
coqc -R . ConLeche HoleFrame.v
coqc -R . ConLeche HoleFitAcc.v
coqc -R . ConLeche FlatPosDeriv.v
coqc -R . ConLeche FlatPosMono.v
coqc -R . ConLeche FlatPosAcc.v
coqc -R . ConLeche BoundInvariant.v
coqc -R . ConLeche FieldWalkFacts.v
coqc -R . ConLeche FlatTeleAcc.v
coqc -R . ConLeche FlatReading.v
coqc -R . ConLeche NormalTeleAcc.v
coqc -R . ConLeche U4Slots.v
coqc -R . ConLeche FieldInvariants.v
coqc -R . ConLeche CtorWalkFacts.v
coqc -R . ConLeche CtorReturn.v
coqc -R . ConLeche FlatBlockAccess.v
coqc -R . ConLeche CtorDataExtraction.v
coqc -R . ConLeche InductiveValues.v
coqc -R . ConLeche FlatBlockValues.v
coqc -R . ConLeche ReplacementReading.v
coqc -R . ConLeche FreeReplacementReading.v
coqc -R . ConLeche CrestReading.v
coqc -R . ConLeche FormerReplacementReading.v
coqc -R . ConLeche NormalTelescopeReading.v
coqc -R . ConLeche ParameterReading.v
coqc -R . ConLeche DeclaredCrestReading.v
coqc -R . ConLeche ConstructorTypeReading.v
coqc -R . ConLeche ConstructorReturnTyping.v
coqc -R . ConLeche FlatBlockTyping.v
coqc -R . ConLeche CtorCheckFacts.v
coqc -R . ConLeche ReplacementSpines.v
coqc -R . ConLeche ParameterSpines.v
coqc -R . ConLeche CrestReturnFacts.v
coqc -R . ConLeche BlockHoleFacts.v
coqc -R . ConLeche AcceptedCtorReturn.v
coqc -R . ConLeche FlatConstructorInstall.v
coqc -R . ConLeche BlockParameterValues.v
coqc -R . ConLeche CurriedConstructorInstall.v
coqc -R . ConLeche CurriedFormerInstall.v
coqc -R . ConLeche Frontend.v
coqc -R . ConLeche ScanTypes.v
coqc -R . ConLeche Scan.v
coqc -R . ConLeche ExportC.v
coqc -R . ConLeche ScanTests.v
coqc -R . ConLeche EnvExtend.v
coqc -R . ConLeche InductiveValueTransfer.v
coqc -R . ConLeche ResolvedReading.v
coqc -R . ConLeche CurriedValueTransfer.v
coqc -R . ConLeche ReadNameSupport.v
coqc -R . ConLeche ResolvedBlockValues.v
coqc -R . ConLeche FormerEnvInstall.v
coqc -R . ConLeche ConstructorEnvInstall.v
coqc -R . ConLeche EnvironmentGrowth.v
coqc -R . ConLeche GrowingReading.v
coqc -R . ConLeche FormerCheckFacts.v
coqc -R . ConLeche FormerBlockInstall.v
coqc -R . ConLeche AcceptedFormerInstall.v
coqc -R . ConLeche DeclaredValueLevels.v
coqc -R . ConLeche AssignedFormerApplications.v
coqc -R . ConLeche ConstructorGroupFacts.v
coqc -R . ConLeche ConstructorGroupInstall.v
coqc -R . ConLeche DatumDeclaredLevels.v
coqc -R . ConLeche ConstructorBatchInstall.v
coqc -R . ConLeche ConstructorBatchFacts.v
coqc -R . ConLeche UnionRec.v
coqc -R . ConLeche ConstructorDecoding.v
coqc -R . ConLeche IndexedFitMono.v
coqc -R . ConLeche IndexedGraphRec.v
coqc -R . ConLeche FieldPrefixTyping.v
coqc -R . ConLeche RecursiveLeaf.v
coqc -R . ConLeche DirectRecursiveCalls.v
coqc -R . ConLeche FlatFieldTelescope.v
coqc -R . ConLeche TelescopeRecursiveCalls.v
coqc -R . ConLeche RecursiveHypothesis.v
coqc -R . ConLeche RecursiveMinor.v
coqc -R . ConLeche FlatRecursor.v
coqc -R . ConLeche OpenTelescopeReading.v
coqc -R . ConLeche GeneratedLambdaReading.v
coqc -R . ConLeche GeneratedIHReading.v
coqc -R . ConLeche SourceCapabilities.v
coqc -R . ConLeche SourceValues.v
coqc -R . ConLeche SourceScopes.v
coqc -R . ConLeche NatOperationInstall.v
coqc -R . ConLeche NatInstall.v
coqc -R . ConLeche KernelMonotone.v
coqc -R . ConLeche NatIota.v
coqc -R . ConLeche NatIotaExecution.v
coqc -R . ConLeche QuotSignatures.v
coqc -R . ConLeche QuotInterpretation.v
coqc -R . ConLeche QuotInstall.v
coqc -R . ConLeche QuotIota.v
coqc -R . ConLeche QuotIotaSound.v
coqc -R . ConLeche QuotIotaExecution.v
coqc -R . ConLeche EqInterpretation.v
coqc -R . ConLeche EqInstall.v
coqc -R . ConLeche ZeroInstall.v
coqc -R . ConLeche BasisTests.v
coqc -R . ConLeche GrowingModels.v
coqc -R . ConLeche MainTheorem.v
coqc -R . ConLeche NatAfterDeclarations.v
coqc -R . ConLeche QuotAfterDeclarations.v
coqc -R . ConLeche CoreMainTheorem.v
coqc -R . ConLeche ExportCapstone.v
coqc -R . ConLeche Tests.v
coqc -R . ConLeche TupleProjection.v
coqc -R . ConLeche IndexUniverse.v
coqc -R . ConLeche CurriedIndexRecursor.v
coqc -R . ConLeche ClassMajorFacts.v
coqc -R . ConLeche FlatStateTable.v
coqc -R . ConLeche FlatRecordedData.v
coqc -R . ConLeche ClassCtorFacts.v
coqc -R . ConLeche RestoredCtorReading.v
coqc -R . ConLeche NatRecurrenceGround.v
coqc -R . ConLeche NatSubstitution.v
coqc -R . ConLeche NatEquationContext.v
coqc -R . ConLeche NatEquationTyping.v
coqc -R . ConLeche NatEquationFragment.v
coqc -R . ConLeche NatEquationInstall.v
coqc -R . ConLeche NatEquationLaws.v
coqc -R . ConLeche NatOperationGrowth.v
coqc -R . ConLeche NatEquationInvariant.v
coqc -R . ConLeche SourceCertifiedNat.v
coqc -R . ConLeche ClassFieldFacts.v
coqc -R . ConLeche ClassReadBounds.v
coqc -R . ConLeche ClassFieldBounds.v
coqc -R . ConLeche ClassMemberTargets.v
coqc -R . ConLeche RestoredTelescopeSyntax.v
coqc -R . ConLeche NatWfChecks.v
coqc -R . ConLeche NatWfRunFacts.v
coqc -R . ConLeche SourceCheckedTerm.v
coqc -R . ConLeche NatDefinitionStage.v
coqc -R . ConLeche NatWfSubstitution.v
coqc -R . ConLeche NatWfCertificate.v
coqc -R . ConLeche RestoredTelescopeReading.v
coqc -R . ConLeche RecordedFieldReading.v
coqc -R . ConLeche RestoredRecursivePath.v
coqc -R . ConLeche RecursivePathCount.v
coqc -R . ConLeche RestoredFieldPaths.v
coqc -R . ConLeche CheckedRecursivePaths.v
coqc -R . ConLeche RecursiveImageFrames.v
coqc -R . ConLeche NatWfTyping.v
coqc -R . ConLeche NatWfStatements.v
coqc -R . ConLeche NatWfEquality.v
coqc -R . ConLeche NatWfFrames.v
coqc -R . ConLeche NatWfContext.v
coqc -R . ConLeche NatWfApplied.v
coqc -R . ConLeche NatWfInstallation.v
coqc -R . ConLeche OrdinaryRestoration.v
coqc -R . ConLeche GeneratedSlotKinds.v
coqc -R . ConLeche GeneratedSlotList.v
coqc -R . ConLeche GeneratedSlotTargets.v
coqc -R . ConLeche GeneratedSlotModel.v
coqc -R . ConLeche ClassOwnMetadata.v
coqc -R . ConLeche RecursiveIndexReading.v
coqc -R . ConLeche MotiveSlotFacts.v
coqc -R . ConLeche GeneratedMotiveReading.v
coqc -R . ConLeche GeneratedPrefixValues.v
coqc -R . ConLeche MinorSlotFacts.v
coqc -R . ConLeche GeneratedMinorReading.v
coqc -R . ConLeche GeneratedPrefixReading.v
coqc -R . ConLeche NatWfClauses.v
coqc -R . ConLeche NatWfAccepted.v
coqc -R . ConLeche NatWfValueClauses.v
coqc -R . ConLeche NatWfInvariant.v
coqc -R . ConLeche NatCertifiedDefinition.v
coqc -R . ConLeche NatWfGroundContext.v
coqc -R . ConLeche TelescopeFunctionReading.v
coqc -R . ConLeche RestoredPathDomains.v
coqc -R . ConLeche GeneratedIHTypeReading.v
coqc -R . ConLeche GeneratedIHValueReading.v
coqc -R . ConLeche NatWfDivMod.v
coqc -R . ConLeche NatWfGcdShift.v
coqc -R . ConLeche NatBitRecurrences.v
coqc -R . ConLeche NatWfBits.v
coqc -R . ConLeche NatWfGround.v
coqc -R . ConLeche RecursiveIndexFit.v
coqc -R . ConLeche RecursiveSlotModel.v
coqc -R . ConLeche GeneratedSlotReading.v
coqc -R . ConLeche FlatRecursorValue.v
coqc -R . ConLeche CurriedBlockRecursor.v
coqc -R . ConLeche GraphRecTransfer.v
coqc -R . ConLeche SourceIotaCertificates.v
coqc -R . ConLeche TelescopeSubstitution.v
coqc -R . ConLeche SourceIotaTeleFit.v
coqc -R . ConLeche SourceQuotCertificates.v
coqc -R . ConLeche SourceSpines.v
coqc -R . ConLeche SourceQuotExecution.v
coqc -R . ConLeche SourceQuotSpines.v
coqc -R . ConLeche SourceQuotReduction.v
coqc -R . ConLeche SourceQuotIndReduction.v
coqc -R . ConLeche RecursivePathSupport.v
coqc -R . ConLeche RecursorValueTransfer.v
coqc -R . ConLeche CurriedRecursorTransfer.v
coqc -R . ConLeche RecursorReadingInvariance.v
coqc -R . ConLeche AssignedRecursorReading.v
coqc -R . ConLeche RecursorValueLevels.v
coqc -R . ConLeche GeneratedRecursorTypeReading.v
coqc -R . ConLeche SpecializedTelescopeDomains.v
coqc -R . ConLeche SourceIdentitySpines.v
coqc -R . ConLeche SourceIdentityUnwrap.v
coqc -R . ConLeche PropReadInstantiation.v
coqc -R . ConLeche PropReadOpening.v
coqc -R . ConLeche PropReadLevels.v
coqc -R . ConLeche SourceTypeFormer.v
coqc -R . ConLeche SourceTypeSortHead.v
coqc -R . ConLeche SourceTypeSort.v
coqc -R . ConLeche SourceLevelSupport.v
coqc -R . ConLeche SourceFastHead.v
coqc -R . ConLeche SourceFastPoint.v
coqc -R . ConLeche GeneratedMajorReading.v
coqc -R . ConLeche GeneratedMotiveTyping.v
coqc -R . ConLeche PrefixParameterValues.v
coqc -R . ConLeche ParameterContextBridge.v
coqc -R . ConLeche ParameterComparison.v
coqc -R . ConLeche AcceptedParameterFit.v
coqc -R . ConLeche SpecializedTelescopeReading.v
coqc -R . ConLeche StoredRecursorType.v
coqc -R . ConLeche SourceCertifiedKnot.v
coqc -R . ConLeche SourceNativeCertifiedKnot.v
coqc -R . ConLeche SourceScopeAllowed.v
coqc -R . ConLeche SourceMajorPoint.v
coqc -R . ConLeche SourceMajorPreparation.v
coqc -R . ConLeche SourceMajorVerified.v
coqc -R . ConLeche SourceQuotPreparedExecution.v
coqc -R . ConLeche SourceCertifiedSpine.v
coqc -R . ConLeche SourceQuotCertificateSpine.v
coqc -R . ConLeche SourceQuotPreparedValue.v
coqc -R . ConLeche SourceQuotPreparedReduction.v
coqc -R . ConLeche SourceQuotKnotReduction.v
coqc -R . ConLeche NormalTelescopeDomains.v
coqc -R . ConLeche ReplacementDomainReading.v
coqc -R . ConLeche DeclaredFieldDomains.v
coqc -R . ConLeche ConstructorFieldDomains.v
coqc -R . ConLeche GeneratedMinorSlotReading.v
coqc -R . ConLeche MinorArrowReading.v
coqc -R . ConLeche GeneratedMinorTypeReading.v
coqc -R . ConLeche SourceQuotIndPreparedReduction.v
coqc -R . ConLeche SourceHereditaryKnot.v
coqc -R . ConLeche SourceNativeHereditaryKnot.v
coqc -R . ConLeche SourceQuotRunShapes.v
coqc -R . ConLeche SourceQuotDispatch.v
coqc -R . ConLeche SourceNatReduction.v
coqc -R . ConLeche SourceArgumentReduction.v
coqc -R . ConLeche SourceNatMajor.v
coqc -R . ConLeche SourceNatPreparedExecution.v
coqc -R . ConLeche SourceNatKnotReduction.v
coqc -R . ConLeche ParameterResultReading.v
coqc -R . ConLeche CrestResultReading.v
coqc -R . ConLeche AssignedConstructorApplications.v
coqc -R . ConLeche GeneratedMinorConclusion.v
coqc -R . ConLeche ConstructorResultAgreement.v
coqc -R . ConLeche EqIotaValues.v
coqc -R . ConLeche EqIotaReduction.v
coqc -R . ConLeche SourceEqExecution.v
coqc -R . ConLeche SourceEqReduction.v
coqc -R . ConLeche SourceEmptyIota.v
coqc -R . ConLeche SourceBasisEnvironment.v
coqc -R . ConLeche SourceBasisRestrictions.v
coqc -R . ConLeche SourceBasisIota.v
coqc -R . ConLeche SourceBasisKnot.v
coqc -R . ConLeche SourceBasisCapstone.v
coqc -R . ConLeche ClassMotiveOrder.v
coqc -R . ConLeche GeneratedMinorScopes.v
coqc -R . ConLeche GeneratedMinorModel.v
coqc -R . ConLeche ConstructorParameterFit.v
coqc -R . ConLeche AcceptedMinorReadings.v
coqc -R . ConLeche SourceOrdinaryShape.v
coqc -R . ConLeche SourceReservedStructures.v
coqc -R . ConLeche SourceOrdinaryIota.v
coqc -R . ConLeche SourceOrdinaryKnot.v
coqc -R . ConLeche SourceOrdinaryInvariant.v
coqc -R . ConLeche SourceOrdinaryTrace.v
coqc -R . ConLeche GeneratedMinorResolution.v
coqc -R . ConLeche MinorTypeTransfer.v
coqc -R . ConLeche RecordedMinorResolution.v
coqc -R . ConLeche GrowingMinorTypeReading.v
coqc -R . ConLeche GrowingMinorConclusion.v
coqc -R . ConLeche GrowingMinorIndices.v
coqc -R . ConLeche BlockFormerLookups.v
coqc -R . ConLeche MinorDeclarationSupport.v
coqc -R . ConLeche GrowingMinorModel.v
coqc -R . ConLeche SourceBasisStage.v
coqc -R . ConLeche SourceBasisFacts.v
coqc -R . ConLeche SourceBasisPreservation.v
coqc -R . ConLeche SourcePartialIota.v
coqc -R . ConLeche SourcePartialKnot.v
coqc -R . ConLeche SourcePartialInvariant.v
coqc -R . ConLeche SourcePartialTrace.v
coqc -R . ConLeche FrozenConstructorApplications.v
coqc -R . ConLeche FrozenBlockParameters.v
coqc -R . ConLeche InstalledMinorConstructor.v
coqc -R . ConLeche FrozenBlockRecursor.v
coqc -R . ConLeche FrozenFormerReading.v
coqc -R . ConLeche GrowingMotiveTyping.v
coqc -R . ConLeche GrowingStoredRecursorType.v
coqc -R . ConLeche AcceptedPrefixParameters.v
coqc -R . ConLeche SourceCanon.v
coqc -R . ConLeche SourcePins.v
coqc -R . ConLeche SourceInductiveStage.v
coqc -R . ConLeche SourceAxiomPins.v
coqc -R . ConLeche SourceTrustStage.v
coqc -R . ConLeche SourceCheckDecl.v
coqc -R . ConLeche SourceBasicAcceptance.v
coqc -R . ConLeche FrozenRecursorTransfer.v
coqc -R . ConLeche FrozenRecursorInvariance.v
coqc -R . ConLeche AssignedFrozenRecursorReading.v
coqc -R . ConLeche PrefixRestoration.v
coqc -R . ConLeche AcceptedMinorFrames.v
coqc -R . ConLeche GrowingSlotKinds.v
coqc -R . ConLeche GrowingSlotList.v
coqc -R . ConLeche GrowingSlotModel.v
coqc -R . ConLeche BlockPrefixPositions.v
coqc -R . ConLeche BlockPrefixBindings.v
coqc -R . ConLeche SourceFoldFalse.v
coqc -R . ConLeche SourceCheckerSplit.v
coqc -R . ConLeche SourceIndex.v
coqc -R . ConLeche SourceIndexPrefix.v
coqc -R . ConLeche SourcePrepareFront.v
coqc -R . ConLeche SourceFresh.v
coqc -R . ConLeche SourceTrustCompilerModel.v
coqc -R . ConLeche AcceptedSelectedMinor.v
coqc -R . ConLeche AcceptedFormerDomains.v
coqc -R . ConLeche InstalledFormerReading.v
coqc -R . ConLeche AcceptedMotiveRange.v
coqc -R . ConLeche SourceIdentityCertificate.v
coqc -R . ConLeche SourceReduceCertificate.v
coqc -R . ConLeche SourceOfReduceModel.v
coqc -R . ConLeche SourceReduceInvariant.v
coqc -R . ConLeche SourceAxiomInvariant.v
coqc -R . ConLeche SourceTrustedAxiom.v
coqc -R . ConLeche SourceTrackedBasis.v
coqc -R . ConLeche SourceTrackedValues.v
coqc -R . ConLeche SourceTrustedAcceptance.v
coqc -R . ConLeche AcceptedRecursorStages.v
coqc -R . ConLeche AcceptedMotiveModel.v
coqc -R . ConLeche RecordedMinorSelection.v
coqc -R . ConLeche AcceptedPrefixApplications.v
coqc -R . ConLeche StagedSlotModel.v
coqc -R . ConLeche AcceptedMinorModel.v
coqc -R . ConLeche FiniteSlotConstruction.v
coqc -R . ConLeche ConstructedBlockRecursor.v
coqc -R . ConLeche GeneratedDeclarationTyping.v
coqc -R . ConLeche SourcePropextValues.v
coqc -R . ConLeche SourcePropextModel.v
coqc -R . ConLeche SourceChoiceValues.v
coqc -R . ConLeche SourceChoiceModel.v
coqc -R . ConLeche SourceAxiomSemantic.v
coqc -R . ConLeche SourcePinnedAxioms.v
coqc -R . ConLeche SourceAllAxioms.v
coqc -R . ConLeche SourceDeclarationAcceptance.v
coqc -R . ConLeche SourceUsedConstants.v
coqc -R . ConLeche SourceHoistWalk.v
coqc -R . ConLeche SourceHoistIndex.v
coqc -R . ConLeche SourceHoistTargets.v
coqc -R . ConLeche SourceHoistSort.v
coqc -R . ConLeche SourcePreparation.v
coqc -R . ConLeche SourcePreparedFold.v
coqc -R . ConLeche CheckedSlotCounts.v
coqc -R . ConLeche AcceptedSlotConstruction.v
coqc -R . ConLeche FiniteAcceptedSlots.v
coqc -R . ConLeche NamedBlockRecursor.v
coqc -R . ConLeche ConstructedNamedRecursor.v
coqc -R . ConLeche RecursorBatchFacts.v
coqc -R . ConLeche RecursorBatchInstall.v
coqc -R . ConLeche ConstructedRecursorBatch.v
coqc -R . ConLeche SourceBytePipeline.v
coqc -R . ConLeche CachedMap.v
coqc -R . ConLeche CachedState.v
coqc -R . ConLeche CachedMemo.v
coqc -R . ConLeche CachedStored.v
coqc -R . ConLeche CachedLevels.v
coqc -R . ConLeche CachedBulk.v
coqc -R . ConLeche CachedGuards.v
coqc -R . ConLeche GrowingTelescopeFunction.v
coqc -R . ConLeche GrowingIHValueReading.v
coqc -R . ConLeche GrowingSlotReading.v
coqc -R . ConLeche GeneratedRuleSlotReading.v
coqc -R . ConLeche GeneratedRuleValues.v
coqc -R . ConLeche GeneratedRuleRuntime.v
coqc -R . ConLeche GeneratedRecursorLevels.v
coqc -R . ConLeche RecursorNameSelection.v
coqc -R . ConLeche InstalledRecursorReading.v
coqc -R . ConLeche InstalledRuleHypotheses.v
coqc -R . ConLeche GeneratedRuleScopes.v
coqc -R . ConLeche GeneratedRuleApplication.v
coqc -R . ConLeche GeneratedRuleDomains.v
coqc -R . ConLeche InstalledRuleRHS.v
coqc -R . ConLeche CachedEntry.v
coqc -R . ConLeche CachedInvariant.v
coqc -R . ConLeche CachedLevelSubstitution.v
coqc -R . ConLeche CachedHitSound.v
coqc -R . ConLeche ResultRefinement.v
coqc -R . ConLeche IotaRefinement.v
coqc -R . ConLeche MajorRefinement.v
coqc -R . ConLeche ReductionRefinement.v
coqc -R . ConLeche InferenceRefinement.v
coqc -R . ConLeche CertificateRefinement.v
coqc -R . ConLeche EqualityRefinement.v
coqc -R . ConLeche CoreFuelMonotonicity.v
coqc -R . ConLeche FueledComputations.v
coqc -R . ConLeche CachedSimulation.v
coqc -R . ConLeche AcceptedGraphRule.v
coqc -R . ConLeche GeneratedPrefixClosed.v
coqc -R . ConLeche ClassInputClosed.v
coqc -R . ConLeche FlatTableClosed.v
coqc -R . ConLeche AcceptedPrefixScope.v
coqc -R . ConLeche InductiveStageScopes.v
coqc -R . ConLeche AcceptedFlatPrefixScope.v
coqc -R . ConLeche CachedStoredEffects.v
coqc -R . ConLeche CachedSyntaxEffects.v
coqc -R . ConLeche CachedPrimitiveSyntax.v
coqc -R . ConLeche CachedCoreCalls.v
coqc -R . ConLeche BulkFold.v
coqc -R . ConLeche CachedTelescopeSyntax.v
coqc -R . ConLeche CachedReverseBulk.v
coqc -R . ConLeche SpinalInference.v
coqc -R . ConLeche CachedFramedCalls.v
coqc -R . ConLeche AcceptedConstructorGraph.v
coqc -R . ConLeche PositiveConstructorDecode.v
coqc -R . ConLeche InstalledRuleSelection.v
coqc -R . ConLeche InstalledRecursorEntry.v
coqc -R . ConLeche AcceptedInstalledRule.v
coqc -R . ConLeche SemanticTelescopeSpine.v
coqc -R . ConLeche CachedInferenceSpine.v
coqc -R . ConLeche CachedSpineSimulation.v
coqc -R . ConLeche BinderAbstraction.v
coqc -R . ConLeche BinderInference.v
coqc -R . ConLeche PiBinderInference.v
coqc -R . ConLeche CachedBinderInference.v
coqc -R . ConLeche CachedBinderSimulation.v
coqc -R . ConLeche CachedIndexedInference.v
coqc -R . ConLeche CachedBinderFront.v
coqc -R . ConLeche CachedInferenceBody.v
coqc -R . ConLeche AcceptedSpinalRule.v
coqc -R . ConLeche ConstructorApplicationShape.v
coqc -R . ConLeche PositiveCarrierShape.v
coqc -R . ConLeche AcceptedConstructorRule.v
coqc -R . ConLeche SignatureReading.v
coqc -R . ConLeche BareRecursorModel.v
coqc -R . ConLeche CheckedRuleTyping.v
coqc -R . ConLeche TypedLambdaSpine.v
coqc -R . ConLeche GeneratedRuleSpine.v
coqc -R . ConLeche InstalledRuleSpine.v
coqc -R . ConLeche AcceptedRuleSpine.v
coqc -R . ConLeche AcceptedRuleContract.v
coqc -R . ConLeche AcceptedRuleReduction.v
coqc -R . ConLeche CachedInferenceAdapters.v
coqc -R . ConLeche CachedInferenceSimulation.v
coqc -R . ConLeche SpinalReduction.v
coqc -R . ConLeche SpinalReductionSplit.v
coqc -R . ConLeche SpinalReductionSound.v
coqc -R . ConLeche SpinalCoreLoop.v
coqc -R . ConLeche CachedReductionSyntax.v
coqc -R . ConLeche CachedIotaLists.v
coqc -R . ConLeche CachedIotaCertificates.v
coqc -R . ConLeche CachedNative.v
coqc -R . ConLeche CachedLiteralReduction.v
coqc -R . ConLeche CachedProjectionReduction.v
coqc -R . ConLeche ConstructorInstanceShape.v
coqc -R . ConLeche AcceptedInstanceRule.v
coqc -R . ConLeche AcceptedRuleLayout.v
coqc -R . ConLeche UniverseRuleReading.v
coqc -R . ConLeche StoredRuleScopes.v
coqc -R . ConLeche AcceptedUniverseRule.v
coqc -R . ConLeche AcceptedUniverseReduction.v
coqc -R . ConLeche FrozenTypeResult.v
coqc -R . ConLeche AcceptedPropRecursor.v
coqc -R . ConLeche AcceptedRegimeReduction.v
coqc -R . ConLeche StoredRuleMetadata.v
coqc -R . ConLeche AcceptedMetadataReduction.v
coqc -R . ConLeche StoredRuleSelection.v
coqc -R . ConLeche AcceptedSelectedReduction.v
coqc -R . ConLeche AcceptedPreparedReduction.v
coqc -R . ConLeche NonpointRule.v
coqc -R . ConLeche AcceptedPersistentRule.v
coqc -R . ConLeche NonpointRuleSource.v
coqc -R . ConLeche AcceptedSourceRule.v
coqc -R . ConLeche AcceptedSourcePrepared.v
coqc -R . ConLeche CachedProofIrrelevance.v
coqc -R . ConLeche CachedFabrication.v
coqc -R . ConLeche CachedMajorGuards.v
coqc -R . ConLeche CachedMajorTypes.v
coqc -R . ConLeche CachedMajorBranches.v
coqc -R . ConLeche CachedMajorConversion.v
coqc -R . ConLeche CachedMajorPreparation.v
coqc -R . ConLeche CachedFireCheck.v
coqc -R . ConLeche CachedStoredFrames.v
coqc -R . ConLeche CachedIotaPrepared.v
coqc -R . ConLeche CachedIotaReduction.v
coqc -R . ConLeche CachedIotaFrames.v
coqc -R . ConLeche CachedSpinalReduction.v
coqc -R . ConLeche CachedProjectionFrames.v
coqc -R . ConLeche CachedCoreStep.v
coqc -R . ConLeche CachedCoreLoop.v
coqc -R . ConLeche NonpointMajor.v
coqc -R . ConLeche AcceptedMajorLaw.v
coqc -R . ConLeche AcceptedSourceIota.v
coqc -R . ConLeche OrdinaryIotaInstance.v
coqc -R . ConLeche OrdinaryIotaExecution.v
coqc -R . ConLeche AcceptedIotaInstance.v
coqc -R . ConLeche StoredNestedPins.v
coqc -R . ConLeche StoredRecursorLayout.v
coqc -R . ConLeche StoredRulesScopeInstall.v
coqc -R . ConLeche SingletonConstructorDecode.v
coqc -R . ConLeche SingletonFlatRecursor.v
coqc -R . ConLeche SingletonRecursorValue.v
coqc -R . ConLeche CachedNormalFrames.v
coqc -R . ConLeche CachedNormalLoop.v
coqc -R . ConLeche CachedEqualityBasics.v
coqc -R . ConLeche CachedLambdaInner.v
coqc -R . ConLeche CachedOpenedComparison.v
coqc -R . ConLeche CachedLambdaEquality.v
coqc -R . ConLeche CachedQuickEquality.v
coqc -R . ConLeche CachedStructureBody.v
coqc -R . ConLeche CachedStructureCertificates.v
coqc -R . ConLeche CachedEtaCertificate.v
coqc -R . ConLeche CachedAlternatives.v
coqc -R . ConLeche CachedStuckCertificates.v
coqc -R . ConLeche CachedPropRead.v
coqc -R . ConLeche CachedPropositionCertificate.v
coqc -R . ConLeche StoredRhsScopeInstall.v
coqc -R . ConLeche IndexedSingletonFields.v
coqc -R . ConLeche SingletonFieldChecks.v
coqc -R . ConLeche IndexedSingletonDecode.v
coqc -R . ConLeche IndexedSingletonFlatRecursor.v
coqc -R . ConLeche IndexedSingletonRecursorValue.v
coqc -R . ConLeche OpenFieldContext.v
coqc -R . ConLeche CheckedSingletonDomains.v
coqc -R . ConLeche SingletonIndexTransport.v
coqc -R . ConLeche SingletonDomainTransport.v
coqc -R . ConLeche OpenTelescopeContext.v
coqc -R . ConLeche LargeEliminationGuard.v
coqc -R . ConLeche RetainedIndexFit.v
coqc -R . ConLeche CheckedZeroDomains.v
coqc -R . ConLeche AcceptedSingletonFields.v
coqc -R . ConLeche CachedDeltaBranches.v
coqc -R . ConLeche CachedDeltaStep.v
coqc -R . ConLeche CachedLazyNative.v
coqc -R . ConLeche CachedLazyLoop.v
coqc -R . ConLeche CachedLazyProjection.v
coqc -R . ConLeche CachedCongruence.v
coqc -R . ConLeche CachedStuckEquality.v
coqc -R . ConLeche CachedPairNormalization.v
coqc -R . ConLeche CachedEqualityTail.v
coqc -R . ConLeche CachedQuickFallback.v
coqc -R . ConLeche CachedEqualityBody.v
coqc -R . ConLeche CachedExecutable.v
coqc -R . ConLeche SourceShift.v
coqc -R . ConLeche SourceShiftFrames.v
coqc -R . ConLeche LargeConstructorGroups.v
coqc -R . ConLeche AcceptedSingletonConditions.v
coqc -R . ConLeche SingletonFrozenRecursor.v
coqc -R . ConLeche AcceptedSingletonPrefix.v
coqc -R . ConLeche AcceptedLargeGraph.v
coqc -R . ConLeche NamedLargeRecursor.v
coqc -R . ConLeche LargeRecursorBatch.v
coqc -R . ConLeche ConstructedLargeBatch.v
coqc -R . ConLeche SourceShiftGuards.v
coqc -R . ConLeche SourceShiftProp.v
coqc -R . ConLeche SourceShiftReduction.v
coqc -R . ConLeche SourceShiftCalls.v
coqc -R . ConLeche SourceShiftProofIrrelevance.v
coqc -R . ConLeche SourceShiftBulk.v
coqc -R . ConLeche SourceShiftInferenceGuards.v
coqc -R . ConLeche SourceShiftInference.v
coqc -R . ConLeche SourceShiftLists.v
coqc -R . ConLeche SourceShiftStructure.v
coqc -R . ConLeche SourceShiftEta.v
coqc -R . ConLeche SourceShiftLambda.v
coqc -R . ConLeche SourceShiftQuick.v
coqc -R . ConLeche SourceBindingContext.v
coqc -R . ConLeche SourceVariableBindings.v
coqc -R . ConLeche SourceOpenBindings.v
coqc -R . ConLeche CrestBindingSyntax.v
coqc -R . ConLeche HoleBindingSyntax.v
coqc -R . ConLeche OpenCanonicalContext.v
coqc -R . ConLeche ParameterSubstitutionTyping.v
coqc -R . ConLeche SourceHoleSatisfaction.v
coqc -R . ConLeche MemberHoleAnnotations.v
coqc -R . ConLeche MemberHoleContext.v
coqc -R . ConLeche FormerLookupFacts.v
coqc -R . ConLeche AcceptedHoleContext.v
coqc -R . ConLeche AcceptedCrestGrading.v
coqc -R . ConLeche NormalSourceFrames.v
coqc -R . ConLeche NormalSourceTyping.v
coqc -R . ConLeche CheckedUniverseDomains.v
coqc -R . ConLeche RetainedFieldBounds.v
coqc -R . ConLeche AbsoluteFieldChecks.v
coqc -R . ConLeche AcceptedCrestContext.v
coqc -R . ConLeche AcceptedFieldBounds.v
coqc -R . ConLeche SourceShiftDelta.v
coqc -R . ConLeche SourceShiftNative.v
coqc -R . ConLeche SourceShiftLazy.v
coqc -R . ConLeche SourceShiftProjection.v
coqc -R . ConLeche SourceShiftLazyProjection.v
coqc -R . ConLeche SourceShiftStuck.v
coqc -R . ConLeche SourceShiftEqualityBody.v
coqc -R . ConLeche SourceShiftNormal.v
coqc -R . ConLeche SourceShiftFabrication.v
coqc -R . ConLeche SourceShiftMajorBranches.v
coqc -R . ConLeche SourceShiftMajorConversion.v
coqc -R . ConLeche SourceShiftMajorPreparation.v
coqc -R . ConLeche SourceShiftIotaLists.v
coqc -R . ConLeche SourceShiftFireCheck.v
coqc -R . ConLeche SourceShiftIota.v
coqc -R . ConLeche SourceShiftCoreBody.v
coqc -R . ConLeche SourceBulkFrames.v
coqc -R . ConLeche SourceProjectionFrames.v
coqc -R . ConLeche SourceInferenceFrames.v
coqc -R . ConLeche SourceKnotShift.v
coqc -R . ConLeche SourceKnotDepth.v
coqc -R . ConLeche RecordedConstructorChecks.v
coqc -R . ConLeche CheckedConstructorConditions.v
coqc -R . ConLeche CheckedLargeGraph.v
coqc -R . ConLeche ConstructedCheckedBatch.v
coqc -R . ConLeche CheckedIndexSorts.v
coqc -R . ConLeche IndexOpening.v
coqc -R . ConLeche CheckedIndexBounds.v
coqc -R . ConLeche RestrictedIndexBounds.v
coqc -R . ConLeche AcceptedIndexBounds.v
coqc -R . ConLeche SourceIndexedGraph.v
coqc -R . ConLeche ConstructedIndexedBatch.v
coqc -R . ConLeche BlockProjectionScopes.v
coqc -R . ConLeche AcceptedParameterCoherence.v
coqc -R . ConLeche ParameterHoleContext.v
coqc -R . ConLeche ConstructorHoleContext.v
coqc -R . ConLeche ParameterCrestConditions.v
coqc -R . ConLeche ConstructorStageConditions.v
coqc -R . ConLeche ConstructedConstructorBatch.v
coqc -R . ConLeche CachedMemoInvariant.v
coqc -R . ConLeche CachedEagerSimulation.v
coqc -R . ConLeche CachedKnotSimulation.v
coqc -R . ConLeche CachedSound.v
coqc -R . ConLeche CachedPartialScopes.v
coqc -R . ConLeche CachedFoundation.v
coqc -R . ConLeche SourceResolveSyntax.v
coqc -R . ConLeche SourceResolveLiteral.v
coqc -R . ConLeche SourceResolveNative.v
coqc -R . ConLeche SourceResolveInference.v
coqc -R . ConLeche SourceResolveMajor.v
coqc -R . ConLeche SourceResolveIota.v
coqc -R . ConLeche SourceResolveReduction.v
coqc -R . ConLeche SourceKnotResolution.v
coqc -R . ConLeche SourceResolveCapabilities.v
coqc -R . ConLeche CachedDeclarationChecks.v
coqc -R . ConLeche CachedDeclarationSimulation.v
coqc -R . ConLeche BlockShapeMetadata.v
coqc -R . ConLeche AcceptedBlockMetadata.v
coqc -R . ConLeche AcceptedDeclaredSupport.v
coqc -R . ConLeche RecognizedConstructorBatch.v
coqc -R . ConLeche FlatNameSupport.v
coqc -R . ConLeche CrestNameSupport.v
coqc -R . ConLeche AcceptedNameContext.v
coqc -R . ConLeche DatumNameSupport.v
coqc -R . ConLeche AcceptedReadSupport.v
coqc -R . ConLeche ReadFormerApplications.v
coqc -R . ConLeche SupportedConstructorBatch.v
coqc -R . ConLeche CachedCheckedValues.v
coqc -R . ConLeche CachedCheckedAcceptance.v
coqc -R . ConLeche SourceResolveStored.v
coqc -R . ConLeche CachedIndexedValues.v
coqc -R . ConLeche CachedIndexedAcceptance.v
coqc -R . ConLeche CachedPending.v
coqc -R . ConLeche CachedInstallDriver.v
coqc -R . ConLeche CachedBasisStage.v
coqc -R . ConLeche CachedBasisAcceptance.v
coqc -R . ConLeche CachedQuotientStage.v
coqc -R . ConLeche CachedAxiomPins.v
coqc -R . ConLeche CachedAxiomStage.v
coqc -R . ConLeche CachedAxiomAcceptance.v
coqc -R . ConLeche SourceIndexOverlay.v
coqc -R . ConLeche CachedReduceCertificate.v
coqc -R . ConLeche CachedReduceStage.v
coqc -R . ConLeche CachedReduceAcceptance.v
coqc -R . ConLeche CachedNatPins.v
coqc -R . ConLeche CachedNatEquations.v
coqc -R . ConLeche CachedWfPins.v
coqc -R . ConLeche FormerLiteralSupport.v
coqc -R . ConLeche ConstructedFormerStage.v
coqc -R . ConLeche ConstructedConstructorStage.v
coqc -R . ConLeche ConstructorReadSupport.v
coqc -R . ConLeche TemporaryConstructorAbsence.v
coqc -R . ConLeche TemporaryConstructorTargets.v
coqc -R . ConLeche NullaryCarrier.v
coqc -R . ConLeche HoleGapPreservation.v
coqc -R . ConLeche SourceKnotGaps.v
coqc -R . ConLeche NonrecursiveCrest.v
coqc -R . ConLeche CachedWfChecks.v
coqc -R . ConLeche CachedWfFrames.v
coqc -R . ConLeche CachedWfMonotonicity.v
coqc -R . ConLeche CachedWfSimulation.v
coqc -R . ConLeche CachedWfVariants.v
coqc -R . ConLeche CachedNatDefinitionStage.v
coqc -R . ConLeche CachedNatAcceptance.v
coqc -R . ConLeche CachedImmediate.v
coqc -R . ConLeche CachedImmediateAcceptance.v
coqc -R . ConLeche SourceEnvironmentPrefix.v
coqc -R . ConLeche CachedImmediateGeometry.v
coqc -R . ConLeche CachedInstallGeometry.v
coqc -R . ConLeche SourceDeferredReassembly.v
coqc -R . ConLeche CachedDeferredAcceptance.v
coqc -R . ConLeche SourceDeclarationFuel.v
coqc -R . ConLeche CachedPendingPreservation.v
coqc -R . ConLeche CachedInstallCases.v
coqc -R . ConLeche CachedTwoPhaseReplay.v
coqc -R . ConLeche CachedStreamAcceptance.v
coqc -R . ConLeche CachedBytePipeline.v
coqc -R . ConLeche FlatFieldGaps.v
coqc -R . ConLeche GapFieldReading.v
coqc -R . ConLeche NonrecursiveOperator.v
coqc -R . ConLeche AcceptedBlockFrames.v
coqc -R . ConLeche AcceptedNonrecursivePrefix.v
coqc -R . ConLeche AcceptedNonrecursiveData.v
coqc -R . ConLeche UnitlikeFieldShape.v
coqc -R . ConLeche SourceUnitlikeCarrier.v
coqc -R . ConLeche UnitlikeIndexShape.v
coqc -R . ConLeche SourceUnitlikeFormer.v
coqc -R . ConLeche NamedUnitlikeFormer.v
coqc -R . ConLeche SourceUnitCertificate.v
coqc -R . ConLeche TemporarySyntaxScopes.v
coqc -R . ConLeche ConstructedUnitTypes.v
coqc -R . ConLeche UnitTypeInvariant.v
coqc -R . ConLeche ConstructedUnitCertificate.v
coqc -R . ConLeche CachedBlockOps.v
coqc -R . ConLeche CachedBlockInstall.v
coqc -R . ConLeche CachedBlockPositivity.v
coqc -R . ConLeche CachedBlockRecCheck.v
coqc -R . ConLeche CachedBlockTail.v
coqc -R . ConLeche CachedConcreteFrontend.v
coqc -R . ConLeche CachedBlockErasure.v
coqc -R . ConLeche CachedBlockFormerErasure.v
coqc -R . ConLeche CachedBlockConstructorErasure.v
coqc -R . ConLeche CachedPositivityErasure.v
coqc -R . ConLeche BlockLookupCongruence.v
coqc -R . ConLeche CachedRecursorClassErasure.v
coqc -R . ConLeche BasisRecursorDispatch.v
coqc -R . ConLeche TemporaryBasisFacts.v
coqc -R . ConLeche SourceUnitKnot.v
coqc -R . ConLeche ConstructedTemporaryKnot.v
coqc -R . ConLeche SourceFramedReading.v
coqc -R . ConLeche SourceFlatAccessibility.v
coqc -R . ConLeche SourceFlatReading.v
coqc -R . ConLeche SourceFieldAccessibility.v
coqc -R . ConLeche SourceFieldInvariants.v
coqc -R . ConLeche SourceFlatBlockAccessibility.v
coqc -R . ConLeche SourceTelescopeReading.v
coqc -R . ConLeche SourceInductiveValues.v
coqc -R . ConLeche SourceConstructorTyping.v
coqc -R . ConLeche CachedRecursorGenerationErasure.v
coqc -R . ConLeche CachedRecursorRulesErasure.v
coqc -R . ConLeche CachedGenRecErasure.v
coqc -R . ConLeche CachedBlockDriver.v
coqc -R . ConLeche CachedMappedErasure.v
coqc -R . ConLeche CachedFormerInstallErasure.v
coqc -R . ConLeche CachedStoredBlockErasure.v
coqc -R . ConLeche CachedBlockTailErasure.v
coqc -R . ConLeche CachedBlockQueries.v
coqc -R . ConLeche BlockStageRefinement.v
coqc -R . ConLeche CachedFormerTelescopeSimulation.v
coqc -R . ConLeche CachedFormerNormalization.v
coqc -R . ConLeche CachedFormerChecks.v
coqc -R . ConLeche CachedDomainSimulation.v
coqc -R . ConLeche CachedFormerAgreement.v
coqc -R . ConLeche CachedFormerInstallation.v
coqc -R . ConLeche CachedBlockStatic.v
coqc -R . ConLeche SourceFlatConstructorInstall.v
coqc -R . ConLeche SourceCurriedConstructor.v
coqc -R . ConLeche SourceConstructorAnnotations.v
coqc -R . ConLeche SourceConstructorGroup.v
coqc -R . ConLeche SourceConstructorBatch.v
coqc -R . ConLeche SourceDeclaredSupport.v
coqc -R . ConLeche SourceRetainedTyping.v
coqc -R . ConLeche SourceRetainedBounds.v
coqc -R . ConLeche SourceConstructorSizing.v
coqc -R . ConLeche SourceSupportedConstructorBatch.v
coqc -R . ConLeche SourceTemporaryResolve.v
coqc -R . ConLeche SourceLiteralInputs.v
coqc -R . ConLeche SourceDatumLiterals.v
coqc -R . ConLeche SourceConstructorStage.v
coqc -R . ConLeche CachedFieldFrames.v
coqc -R . ConLeche CachedFieldSortSimulation.v
coqc -R . ConLeche CachedGuardLists.v
coqc -R . ConLeche CachedConstructorSimulation.v
coqc -R . ConLeche CachedConstructorGroups.v
coqc -R . ConLeche CachedIndexSortSimulation.v
coqc -R . ConLeche CachedConstructorStatic.v
coqc -R . ConLeche NestLookupContext.v
coqc -R . ConLeche NestLookupWalk.v
coqc -R . ConLeche NestLookupBlock.v
coqc -R . ConLeche CachedBlockPassErasure.v
coqc -R . ConLeche NestCrestFrames.v
coqc -R . ConLeche NestContainerFrames.v
coqc -R . ConLeche SourceFlatPassWitness.v
coqc -R . ConLeche SourceFlatPassModel.v
coqc -R . ConLeche SourceFieldPath.v
coqc -R . ConLeche SourceGrowingSlots.v
coqc -R . ConLeche SourceSlotConstruction.v
coqc -R . ConLeche SourceFiniteSlots.v
coqc -R . ConLeche SourceConstructorStored.v
coqc -R . ConLeche SourceFieldPrefix.v
coqc -R . ConLeche SourceTelescopeCalls.v
coqc -R . ConLeche SourceRecursiveHypothesis.v
coqc -R . ConLeche SourceRecursiveMinor.v
coqc -R . ConLeche SourceFlatRecursor.v
coqc -R . ConLeche SourceFlatRecursorValue.v
coqc -R . ConLeche SourceFrozenRecursor.v
coqc -R . ConLeche SourcePrefixConditions.v
coqc -R . ConLeche SourceRecursiveIndexFit.v
coqc -R . ConLeche SourceSlotModel.v
coqc -R . ConLeche SourceGeneratedSlotReading.v
coqc -R . ConLeche SourceMinorSlotReading.v
coqc -R . ConLeche SourceTelescopeDomains.v
coqc -R . ConLeche SourceConstructorDomains.v
coqc -R . ConLeche SourceMinorReadings.v
coqc -R . ConLeche SourceMinorFrames.v
coqc -R . ConLeche SourceMinorReturn.v
coqc -R . ConLeche SourceGrowingMinor.v
coqc -R . ConLeche SourceSelectedMinor.v
coqc -R . ConLeche SourceAcceptedMinorModel.v
coqc -R . ConLeche SourceRecursorTargets.v
coqc -R . ConLeche SourceFrozenInvariance.v
coqc -R . ConLeche SourceNamedRecursor.v
coqc -R . ConLeche SourceRecursorBatch.v
coqc -R . ConLeche SourceConstructedRecursors.v
coqc -R . ConLeche SourceCheckedRecursors.v
coqc -R . ConLeche NestStoredConstructors.v
coqc -R . ConLeche BlockPositivityRefinement.v
coqc -R . ConLeche CachedNestFieldsSimulation.v
coqc -R . ConLeche CachedNestConstructorsSimulation.v
coqc -R . ConLeche NestContainerGeometry.v
coqc -R . ConLeche CachedNestContainerSimulation.v
coqc -R . ConLeche CachedNestPosSimulation.v
coqc -R . ConLeche NestRootFrames.v
coqc -R . ConLeche CachedNestRootSimulation.v
coqc -R . ConLeche CachedAbsSortsSimulation.v
coqc -R . ConLeche CachedBlockPositivitySimulation.v
coqc -R . ConLeche CachedNestSeedsSimulation.v
coqc -R . ConLeche NullaryConstructorTyping.v
coqc -R . ConLeche SourceNullaryEta.v
coqc -R . ConLeche NullaryEtaMetadata.v
coqc -R . ConLeche SourceStructureKnot.v
coqc -R . ConLeche ConstructorBasisFacts.v
coqc -R . ConLeche ConstructedConstructorKnot.v
coqc -R . ConLeche SourceRecursorStage.v
coqc -R . ConLeche CanonicalParameterFrames.v
coqc -R . ConLeche CachedPureEffects.v
coqc -R . ConLeche ClassParameterFrames.v
coqc -R . ConLeche CachedClassReadEffects.v
coqc -R . ConLeche BlockClassRefinement.v
coqc -R . ConLeche ClassMajorFrames.v
coqc -R . ConLeche CachedClassPinsSimulation.v
coqc -R . ConLeche CachedClassMajorsSimulation.v
coqc -R . ConLeche CachedBlockClassesSimulation.v
coqc -R . ConLeche BlockParameterFrames.v
coqc -R . ConLeche ClassSeedFrames.v
coqc -R . ConLeche BlockCheckedFrames.v
coqc -R . ConLeche CachedBlockPassSimulation.v
coqc -R . ConLeche SourceFlatTableClosed.v
coqc -R . ConLeche SourceFlatPrefixScope.v
coqc -R . ConLeche SourceRecursorWitness.v
coqc -R . ConLeche SourceGeneratedRecursorStage.v
coqc -R . ConLeche SourcePassClassWitness.v
coqc -R . ConLeche SourceTableModel.v
coqc -R . ConLeche SourceOwnTargets.v
coqc -R . ConLeche SourceFlatBlockModel.v
coqc -R . ConLeche ClassComparisonFrames.v
coqc -R . ConLeche CachedClassComparisonSimulation.v
coqc -R . ConLeche ClassOpenersFrames.v
coqc -R . ConLeche BlockGeneratedRefinement.v
coqc -R . ConLeche CachedClassNormalsSimulation.v
coqc -R . ConLeche CachedClassFieldsSimulation.v
coqc -R . ConLeche CachedClassConstructorsSimulation.v
coqc -R . ConLeche CachedGeneratedTypesSimulation.v
coqc -R . ConLeche CachedRuleQueries.v
coqc -R . ConLeche CachedGeneratedRulesSimulation.v
coqc -R . ConLeche CachedBareRecursorsStatic.v
coqc -R . ConLeche CachedClassFormerEffects.v
coqc -R . ConLeche CachedGeneratedStageSimulation.v
coqc -R . ConLeche CachedMappedEffects.v
coqc -R . ConLeche CachedTableEffects.v
coqc -R . ConLeche BlockPassFrames.v
coqc -R . ConLeche CachedBlockTailSimulation.v
coqc -R . ConLeche BlockDriverRefinement.v
coqc -R . ConLeche BlockStaticClosure.v
coqc -R . ConLeche CachedBlockSimulation.v
coqc -R . ConLeche SourceGeneralFuel.v
coqc -R . ConLeche CachedGeneralImmediate.v
coqc -R . ConLeche SourceStaticClosure.v
coqc -R . ConLeche CachedConcreteSimulation.v
coqc -R . ConLeche SourceGeneralPrefix.v
coqc -R . ConLeche SourceFreshBatch.v
coqc -R . ConLeche BlockInstallGeometry.v
coqc -R . ConLeche BlockRecursorGeometry.v
coqc -R . ConLeche BlockTableGeometry.v
coqc -R . ConLeche SourceBlockGeometry.v
coqc -R . ConLeche SourceDeferredStatic.v
coqc -R . ConLeche CachedGeneralGeometry.v
coqc -R . ConLeche CachedGeneralInstall.v
coqc -R . ConLeche CachedGeneralDeferred.v
coqc -R . ConLeche CachedGeneralReplay.v
coqc -R . ConLeche CachedGeneralFrontend.v
coqc -R . ConLeche SourceSingletonFields.v
coqc -R . ConLeche SourceRetainedIndexFit.v
coqc -R . ConLeche SourceSingletonConditions.v
coqc -R . ConLeche SourceSingletonPrefix.v
coqc -R . ConLeche SourceSingletonGraph.v
coqc -R . ConLeche SourceSingletonValue.v
coqc -R . ConLeche SourceSingletonFrozen.v
coqc -R . ConLeche NestedClause.v
coqc -R . ConLeche NestedRec.v
coqc -R . ConLeche IndexedClause.v
coqc -R . ConLeche SourceAcceptedLargeGraph.v
coqc -R . ConLeche SourceNamedLargeRecursor.v
coqc -R . ConLeche SourceLargeRecursorBatch.v
coqc -R . ConLeche SourceConstructedLargeRecursors.v
coqc -R . ConLeche SourceCheckedLargeRecursors.v
coqc -R . ConLeche SourceLargeRecursorStage.v
coqc -R . ConLeche SourceGeneratedLargeRecursorStage.v
coqc -R . ConLeche SourceFlatEliminationModel.v
coqc -R . ConLeche SourceProjectionSyntax.v
coqc -R . ConLeche SourceBulkReading.v
coqc -R . ConLeche SourceProjectionReading.v
coqc -R . ConLeche SourceProjectionTypes.v
coqc -R . ConLeche SourceProjectionTyping.v
coqc -R . ConLeche SourceProjectionFields.v
coqc -R . ConLeche SourceProjectionReduction.v
coqc -R . ConLeche SourceModelExtension.v
coqc -R . ConLeche SourceComparisonValues.v
coqc -R . ConLeche SourceEtaValues.v
coqc -R . ConLeche SourceStructureEta.v
coqc -R . ConLeche SourceProjectionInferIO.v
coqc -R . ConLeche SourceInstalledKnot.v
coqc -R . ConLeche SourceProjectionInvariant.v
coqc -R . ConLeche SourceEtaInvariant.v
coqc -R . ConLeche SourceTablePresence.v
coqc -R . ConLeche SourceDataInvariant.v
coqc -R . ConLeche SourceInstalledResolution.v
coqc -R . ConLeche SourceBasisResolution.v
coqc -R . ConLeche NestedGraphRec.v
coqc -R . ConLeche PropMajor.v
coqc -R . ConLeche IotaPropWhen.v
coqc -R . ConLeche BareRecursorFacts.v
coqc -R . ConLeche SourceCertifiedConstant.v
coqc -R . ConLeche SourceCertifiedResidual.v
coqc -R . ConLeche SourceIotaIndexReading.v
coqc -R . ConLeche ConstructorResidualSyntax.v
coqc -R . ConLeche SourceGrowingSlotReading.v
coqc -R . ConLeche SourceInstalledRecursorReading.v
coqc -R . ConLeche SourceGeneratedRuleRuntime.v
coqc -R . ConLeche SourceInstalledRuleHypotheses.v
coqc -R . ConLeche SourceInstalledRuleRHS.v
coqc -R . ConLeche SourcePositiveConstructorDecode.v
coqc -R . ConLeche SourceInstalledRecursorEntry.v
coqc -R . ConLeche SourceAcceptedInstalledRule.v
coqc -R . ConLeche SourceRecursorEvidence.v
coqc -R . ConLeche SourceBasisRecursorEvidence.v
coqc -R . ConLeche SourceConstructorResidual.v
coqc -R . ConLeche ValueSpineComparison.v
coqc -R . ConLeche SourceActiveEta.v
coqc -R . ConLeche NullaryConstructorValues.v
coqc -R . ConLeche NullaryValueEta.v
coqc -R . ConLeche StoredEtaLinks.v
coqc -R . ConLeche SourceInstalledInvariant.v
coqc -R . ConLeche SourceInstalledBasis.v
coqc -R . ConLeche SourceInstalledValues.v
coqc -R . ConLeche CachedInstalledFoundation.v
coqc -R . ConLeche SourceFoundation.v
coqc -R . ConLeche SourceInstalledBasisGrowth.v
coqc -R . ConLeche SourceFoundationBasis.v
coqc -R . ConLeche SourceFoundationValues.v
coqc -R . ConLeche SourceFoundationAxioms.v
coqc -R . ConLeche SourceInstalledReduce.v
coqc -R . ConLeche SourceResolutionNames.v
coqc -R . ConLeche SourceGeneratedResolution.v
coqc -R . ConLeche SourceResolutionExtension.v
coqc -R . ConLeche SourceResolutionTables.v
coqc -R . ConLeche SourceResolutionRecursors.v
coqc -R . ConLeche SourceResolutionStages.v
coqc -R . ConLeche SourceBlockResolution.v
coqc -R . ConLeche SourceConstructorFields.v
coqc -R . ConLeche SourceTableFields.v
coqc -R . ConLeche SourceConstructorArity.v
coqc -R . ConLeche SourceTableOrigins.v
coqc -R . ConLeche SourceTableSubstitution.v
coqc -R . ConLeche SourceUnusedDenotation.v
coqc -R . ConLeche SourceTemporaryData.v
coqc -R . ConLeche GeneralTemporaryResolution.v
coqc -R . ConLeche GeneralTemporaryKnot.v
coqc -R . ConLeche ConstructorFieldValue.v
coqc -R . ConLeche CertifiedTelescopeFields.v
coqc -R . ConLeche SourceActiveKnot.v
coqc -R . ConLeche NewNullaryEtaMetadata.v
coqc -R . ConLeche ConstructorActiveEta.v
coqc -R . ConLeche GeneralConstructorStage.v
coqc -R . ConLeche GeneralConstructorKnot.v
coqc -R . ConLeche GeneralRecursorStage.v
coqc -R . ConLeche GeneralGeneratedRecursorStage.v
coqc -R . ConLeche GeneralFlatEliminationModel.v
coqc -R . ConLeche GeneralBlockConstruction.v
coqc -R . ConLeche GeneralFlatConstruction.v
coqc -R . ConLeche SourceCertifiedInstalledRule.v
coqc -R . ConLeche SourceCarrierShape.v
coqc -R . ConLeche SourceNullaryDecode.v
coqc -R . ConLeche StoredKLinks.v
coqc -R . ConLeche GeneralConstructedFields.v
coqc -R . ConLeche GeneralBlockFields.v
coqc -R . ConLeche SourceTableDomains.v
coqc -R . ConLeche SourceTableParameters.v
coqc -R . ConLeche SourceTableParameterFrame.v
coqc -R . ConLeche SourceTableDomainFrame.v
coqc -R . ConLeche SourceTableBodies.v
coqc -R . ConLeche SourceProjectionGuards.v
coqc -R . ConLeche SourceTableUnused.v
coqc -R . ConLeche SourceRawFieldDomains.v
coqc -R . ConLeche SourceRawTelescope.v
coqc -R . ConLeche SourceTableSelected.v
coqc -R . ConLeche SourceProjectionPayload.v
coqc -R . ConLeche SourceFieldSortChecks.v
coqc -R . ConLeche SourcePreservingLevels.v
coqc -R . ConLeche SourceRawTelescopeGrowth.v
coqc -R . ConLeche SourceRawFieldSorts.v
coqc -R . ConLeche SourceProjectionZeroGuards.v
coqc -R . ConLeche SourceProjectionInjection.v
coqc -R . ConLeche SourceProjectionFieldPoints.v
coqc -R . ConLeche SourceProjectionConstructor.v
coqc -R . ConLeche SourceTableEntries.v
coqc -R . ConLeche SourceStructureFormer.v
coqc -R . ConLeche SourceStructureRows.v
coqc -R . ConLeche SourceRawConstructorPayload.v
coqc -R . ConLeche SourceLevelInstance.v
coqc -R . ConLeche SourceStructureParameters.v
coqc -R . ConLeche SourceStructurePresentation.v
coqc -R . ConLeche KFieldShape.v
coqc -R . ConLeche AcceptedKDecoder.v
coqc -R . ConLeche SourceResidualType.v
coqc -R . ConLeche SourceCaseThreeCerts.v
coqc -R . ConLeche FittedParameterEquality.v
coqc -R . ConLeche CheckedRuleK.v
coqc -R . ConLeche FrozenTelescopeFit.v
coqc -R . ConLeche FrozenCaseThreeCerts.v
coqc -R . ConLeche SourceCaseThreeIndex.v
coqc -R . ConLeche BareRecursorEvidence.v
coqc -R . ConLeche RetagPrefixGrowth.v
coqc -R . ConLeche BareRecursorGrowth.v
coqc -R . ConLeche StoredLfpDatum.v
coqc -R . ConLeche StoredLfpAccess.v
coqc -R . ConLeche StoredContainerCoverage.v
coqc -R . ConLeche StoredLfpTransport.v
coqc -R . ConLeche BareRecursorCapabilities.v
coqc -R . ConLeche BareRecursorData.v
coqc -R . ConLeche StoredContainerGrowth.v
coqc -R . ConLeche SourceIndexArgumentEquality.v
coqc -R . ConLeche HoleCoordinateSupport.v
coqc -R . ConLeche SatisfiedSpine.v
coqc -R . ConLeche BareRecursorKnot.v
coqc -R . ConLeche SourceBareRuleTyping.v
coqc -R . ConLeche SourceKInstalledRule.v
coqc -R . ConLeche SourceCheckedRecursorWitness.v
coqc -R . ConLeche GeneralRecursorWitnessStage.v
coqc -R . ConLeche GeneralGeneratedRecursorWitness.v
coqc -R . ConLeche SourceInstalledRuleSpine.v
coqc -R . ConLeche SourceCertifiedRuleSpine.v
coqc -R . ConLeche SourceCoordinateSupport.v
coqc -R . ConLeche FittedContext.v
coqc -R . ConLeche SourceTableVisible.v
coqc -R . ConLeche GeneralBlockReadings.v
coqc -R . ConLeche GeneralBlockProjection.v
coqc -R . ConLeche GeneralBlockUnits.v
coqc -R . ConLeche GeneralBlockConstructorReading.v
coqc -R . ConLeche GeneralBareRuleTyping.v
coqc -R . ConLeche SourceCertifiedRuleContract.v
coqc -R . ConLeche TelescopeContextTransfer.v
coqc -R . ConLeche AcceptedParameterContexts.v
coqc -R . ConLeche SourceCertifiedKRule.v
coqc -R . ConLeche SourceInstantiatedRuleContract.v
coqc -R . ConLeche PlainFireUniverse.v
coqc -R . ConLeche DeclaredTelescopeFit.v
coqc -R . ConLeche PlainCaseThreeFit.v
coqc -R . ConLeche PlainFireParameters.v
coqc -R . ConLeche SourceConstructorPayloadDomains.v
coqc -R . ConLeche SourceRuntimeResultIndices.v
coqc -R . ConLeche SourceIndexedFormer.v
coqc -R . ConLeche SourceEtaRows.v
coqc -R . ConLeche SourceTelescopeExtension.v
coqc -R . ConLeche SourceStructureReconstruction.v
coqc -R . ConLeche GeneralStructurePayload.v
coqc -R . ConLeche GeneralBlockEtaTargets.v
coqc -R . ConLeche GeneralBlockEta.v
coqc -R . ConLeche SourceTablePresenceBatch.v
coqc -R . ConLeche GeneralBlockTables.v
coqc -R . ConLeche GeneralBlockData.v
coqc -R . ConLeche SourceTelescopeFrames.v
coqc -R . ConLeche SourceRetainedResultIndices.v
coqc -R . ConLeche SourceFrozenResultIndices.v
coqc -R . ConLeche SourceCertifiedPayload.v
coqc -R . ConLeche SourceRuntimeRetainedIndices.v
coqc -R . ConLeche SourceDeclaredValueAgreement.v
coqc -R . ConLeche SourceResidualIndexFit.v
coqc -R . ConLeche PlainCaseThreePayload.v
coqc -R . ConLeche SourceCheckedIndexVector.v
coqc -R . ConLeche SourceBlockConservative.v
coqc -R . ConLeche SourceNativeExtension.v
coqc -R . ConLeche GeneralBlockPreservation.v
coqc -R . ConLeche GeneralBlockFoundation.v
coqc -R . ConLeche GeneralBlockContainerNames.v
coqc -R . ConLeche SourceContainerNames.v
coqc -R . ConLeche StoredZeroFamily.v
coqc -R . ConLeche SourceRetainedConstructor.v
coqc -R . ConLeche SourceCaseThreeArguments.v
coqc -R . ConLeche LfpMajorAgreement.v
coqc -R . ConLeche GeneralEtaFabrication.v
coqc -R . ConLeche GeneralBlockRecursorConstruction.v
coqc -R . ConLeche GeneralFlatWitnessConstruction.v
coqc -R . ConLeche PlainCaseThreeGraphFit.v
coqc -R . ConLeche SourceZeroPresentations.v
coqc -R . ConLeche StoredNatFibre.v
coqc -R . ConLeche StoredUnaryFamily.v
coqc -R . ConLeche StoredUnaryClause.v
coqc -R . ConLeche StoredNatFits.v
coqc -R . ConLeche StoredNatFamily.v
coqc -R . ConLeche SourceNatPresentation.v
coqc -R . ConLeche StoredEqFamily.v
coqc -R . ConLeche StoredEqClause.v
coqc -R . ConLeche SourceEqPresentation.v
coqc -R . ConLeche StoredPresentationVisibility.v
coqc -R . ConLeche SourceBasisStored.v
coqc -R . ConLeche SourceEtaFabrication.v
coqc -R . ConLeche GeneralEtaPreparation.v
coqc -R . ConLeche GeneralBlockCheckedRecursors.v
coqc -R . ConLeche GeneralFlatCheckedConstruction.v
coqc -R . ConLeche GeneralBlockPrefixReading.v
coqc -R . ConLeche StoredEtaSignature.v
coqc -R . ConLeche SourcePassClasses.v
coqc -R . ConLeche SourceNeverPropMajor.v
coqc -R . ConLeche PlainNeverPropUniverse.v
coqc -R . ConLeche StoredRuleOrigins.v
coqc -R . ConLeche SourceMajorEtaPreparation.v
coqc -R . ConLeche GeneralBlockRecursorRuns.v
coqc -R . ConLeche GeneralOwnMajorPreparation.v
coqc -R . ConLeche GeneralBlockRuleSupport.v
coqc -R . ConLeche StoredPresentationAppend.v
coqc -R . ConLeche SourceStoredBasisTransition.v
coqc -R . ConLeche StoredCoverageTransport.v
coqc -R . ConLeche SourceBasisCoverage.v
coqc -R . ConLeche SourceStoredFoundation.v
coqc -R . ConLeche SourceStoredOrdinary.v
coqc -R . ConLeche SourceFoundationValuesGrowth.v
coqc -R . ConLeche SourceStoredValues.v
coqc -R . ConLeche SourceFoundationAxiomsGrowth.v
coqc -R . ConLeche SourceStoredAxioms.v
coqc -R . ConLeche SourceStoredImmediate.v
coqc -R . ConLeche GeneralBlockGraphRule.v
coqc -R . ConLeche GeneralBlockRuntimeHead.v
coqc -R . ConLeche SourcePreparedRuleContext.v
coqc -R . ConLeche SourceRecursorOrigins.v
coqc -R . ConLeche GeneralBlockRecursorEvidence.v
coqc -R . ConLeche GeneralBlockRuntimeFit.v
coqc -R . ConLeche SourceRuntimeArguments.v
coqc -R . ConLeche GeneralBlockCarrierFacts.v
coqc -R . ConLeche GeneralBlockRuleSelection.v
coqc -R . ConLeche StoredIndexedDatum.v
coqc -R . ConLeche BoundedTowerProjection.v
coqc -R . ConLeche IndexProjectionGuard.v
coqc -R . ConLeche StoredIndexedFibre.v
coqc -R . ConLeche StoredIndexedAccess.v
coqc -R . ConLeche AcceptedParameterIndexBounds.v
coqc -R . ConLeche StoredFieldsTyping.v
coqc -R . ConLeche GeneralStoredParameters.v
coqc -R . ConLeche GeneralStoredDatum.v
coqc -R . ConLeche GeneralStoredIndices.v
coqc -R . ConLeche GeneralStoredFieldReading.v
coqc -R . ConLeche SourceNormalFieldTyping.v
coqc -R . ConLeche StoredIndexedFrame.v
coqc -R . ConLeche SourceCandidateIndexFit.v
coqc -R . ConLeche GeneralStoredFields.v
coqc -R . ConLeche GeneralStoredResultFit.v
coqc -R . ConLeche IndexedFrameTransport.v
coqc -R . ConLeche StoredIndexedCarrier.v
coqc -R . ConLeche BoundedTelescopeFrames.v
coqc -R . ConLeche GeneralStoredOperator.v
coqc -R . ConLeche GeneralBlockCallFit.v
coqc -R . ConLeche SourceConstructorInjection.v
coqc -R . ConLeche GeneralBlockKStep.v
coqc -R . ConLeche GeneralBlockRuleUniverse.v
coqc -R . ConLeche SourceOwnRecursorEntries.v
coqc -R . ConLeche GeneralBlockPositiveStep.v
coqc -R . ConLeche GeneralBlockCaseThreeHeads.v
coqc -R . ConLeche GeneralBlockCaseThreeFit.v
coqc -R . ConLeche GeneralBlockCaseThreeStep.v
coqc -R . ConLeche GeneralOwnRecursorEvidence.v
coqc -R . ConLeche GeneralOwnBlockRecursors.v
coqc -R . ConLeche GeneralFlatBlockFoundation.v
coqc -R . ConLeche TupleGroup.v
coqc -R . ConLeche StoredLfpGroup.v
coqc -R . ConLeche StoredFormerSignature.v
coqc -R . ConLeche FittedSpine.v
coqc -R . ConLeche StoredContainerLeaf.v
coqc -R . ConLeche StoredBasisSignatures.v
coqc -R . ConLeche SourceContainerLeaf.v
coqc -R . ConLeche SourceBasisSignatures.v
coqc -R . ConLeche SourceFlatScope.v
coqc -R . ConLeche SourceFlatFoundation.v
coqc -R . ConLeche SourceFlatFalse.v
coqc -R . ConLeche GeneralStoredSignature.v
coqc -R . ConLeche StoredSignatureCoverage.v
coqc -R . ConLeche NestGroupFacts.v
coqc -R . ConLeche SourceFlatCached.v
coqc -R . ConLeche BoundedBlockFrames.v
coqc -R . ConLeche BoundedReadFields.v
coqc -R . ConLeche GeneralStoredScopes.v
coqc -R . ConLeche GeneralStoredValueFrames.v
coqc -R . ConLeche GeneralStoredLeaf.v
coqc -R . ConLeche GeneralStoredConstructorParams.v
coqc -R . ConLeche GeneralStoredConstructorValue.v
coqc -R . ConLeche GeneralStoredClause.v
coqc -R . ConLeche CheckedContainerRows.v
coqc -R . ConLeche GeneralStoredMetadata.v
coqc -R . ConLeche GeneralStoredCoverage.v
coqc -R . ConLeche GeneralStoredBlockFoundation.v
coqc -R . ConLeche SourceStoredFlatFold.v
coqc -R . ConLeche StoredFormerSyntax.v
coqc -R . ConLeche SourceBasisFormerSyntax.v
coqc -R . ConLeche StoredContainerGroup.v
coqc -R . ConLeche TelescopeAgreement.v
coqc -R . ConLeche NestedIndexSyntax.v
coqc -R . ConLeche NestedIndexReading.v
coqc -R . ConLeche NestedPosDeriv.v
coqc -R . ConLeche StoredSyntaxDomains.v
coqc -R . ConLeche SourceBasisSignatureCoverage.v
coqc -R . ConLeche SourceBasisSyntaxCoverage.v
coqc -R . ConLeche StoredBasisModelGrowth.v
coqc -R . ConLeche GeneralStoredSyntax.v
coqc -R . ConLeche StoredConstructorReading.v
coqc -R . ConLeche StoredConstructorFacts.v
coqc -R . ConLeche GeneralStoredCtorMetadata.v
coqc -R . ConLeche CanonicalCrestSyntax.v
coqc -R . ConLeche GeneralStoredCtorContext.v
coqc -R . ConLeche CanonicalHoleSyntax.v
coqc -R . ConLeche CanonicalHoleContext.v
coqc -R . ConLeche GeneralStoredHoleContext.v
coqc -R . ConLeche SourcePassUniform.v
coqc -R . ConLeche GeneralStoredCtorCanonical.v
coqc -R . ConLeche CanonicalCrestSupport.v
coqc -R . ConLeche GeneralStoredCtorReading.v
coqc -R . ConLeche SourceBasisCtorReading.v
coqc -R . ConLeche StoredCtorCoverage.v
coqc -R . ConLeche SourceBasisCtorCoverage.v
coqc -R . ConLeche StoredFormerLevels.v
coqc -R . ConLeche SourceSignedFoundation.v
coqc -R . ConLeche SourceBasisLevels.v
coqc -R . ConLeche SourceSignedBasis.v
coqc -R . ConLeche SourceSignedOrdinary.v
coqc -R . ConLeche SourceSignedValues.v
coqc -R . ConLeche SourceSignedAxioms.v
coqc -R . ConLeche NestedCacheFacts.v
coqc -R . ConLeche NestedPosFacts.v
coqc -R . ConLeche NestedPosFunctional.v
coqc -R . ConLeche NestedPosRecords.v
coqc -R . ConLeche TelescopeN2.v
coqc -R . ConLeche NestedFieldDerivation.v
coqc -R . ConLeche NestedPosShape.v
coqc -R . ConLeche SourceNestedReading.v
coqc -R . ConLeche SourceNestedTelescope.v
coqc -R . ConLeche StoredDerivedGroup.v
coqc -R . ConLeche SourcePreludeBytes.v
coqc -R . ConLeche SourcePreludeParse.v
coqc -R . ConLeche SourcePreludeFrontend.v
coqc -R . ConLeche SourceDefaultFrontend.v
coqc -R . ConLeche SourcePreludeState.v
coqc -R . ConLeche SourcePreludeFoundation.v
coqc -R . ConLeche NestedConstructorDerivation.v
coqc -R . ConLeche NestedFrameDerivation.v
coqc -R . ConLeche NestedInstantiationDepth.v
coqc -R . ConLeche NestedContainerDerivation.v
coqc -R . ConLeche NestedOccurrenceDerivation.v
coqc -R . ConLeche NestedRunDerivation.v
coqc -R . ConLeche SourceDefaultFalse.v
coqc -R . ConLeche GeneralStoredLevels.v
coqc -R . ConLeche GeneralSignedBlockFoundation.v
coqc -R . ConLeche SourceSignedFlatFold.v
coqc -R . ConLeche SourceSignedCached.v
coqc -R . ConLeche StoredInstantiatedDomains.v
coqc -R . ConLeche SourceNestedRun.v
coqc -R . ConLeche NestedRootContext.v
coqc -R . ConLeche NestedRootDerivation.v
coqc -R . ConLeche NestedSeedDerivation.v
coqc -R . ConLeche ClassSeedLeaves.v
coqc -R . ConLeche ClassSeedInputs.v
coqc -R . ConLeche NestedPassDerivation.v
coqc -R . ConLeche SourceNestedPass.v
coqc -R . ConLeche TelescopeInstantiationShape.v
coqc -R . ConLeche RawTelescopeN2.v
coqc -R . ConLeche StoredIndexN2.v
coqc -R . ConLeche StoredContainerN2.v
coqc -R . ConLeche SourceSignedPrelude.v
coqc -R . ConLeche SourceSignedDefault.v
coqc -R . ConLeche FormerOutsideLookup.v
coqc -R . ConLeche StoredFormerContext.v
coqc -R . ConLeche SourceSignedContext.v
coqc -R . ConLeche ClassOutsideFacts.v
coqc -R . ConLeche StoredClassTarget.v
coqc -R . ConLeche StoredClassArity.v
coqc -R . ConLeche SourceSignedClasses.v
coqc -R . ConLeche TelescopeFamilyOrder.v
coqc -R . ConLeche StoredContainerOrder.v
coqc -R . ConLeche NestedHoleRelation.v
coqc -R . ConLeche StoredGroupCoordinates.v
coqc -R . ConLeche StoredGroupValues.v
coqc -R . ConLeche NestedHolePositions.v
coqc -R . ConLeche NestedAccessibilityRelation.v
coqc -R . ConLeche StoredGroupArity.v
coqc -R . ConLeche StoredGroupRelation.v
coqc -R . ConLeche StoredHoleSupport.v
coqc -R . ConLeche StoredCanonicalHole.v
coqc -R . ConLeche StoredCanonicalContext.v
coqc -R . ConLeche StoredCanonicalFields.v
coqc -R . ConLeche StoredNestedClause.v
coqc -R . ConLeche StoredFamilySelection.v
coqc -R . ConLeche StoredClassSelection.v
coqc -R . ConLeche StoredSelectedGroup.v
coqc -R . ConLeche SourceSelectedClassLeaf.v
coqc -R . ConLeche NestedSubstitutionSyntax.v
coqc -R . ConLeche NestedCanonicalLevels.v
coqc -R . ConLeche NestedReplacementCongruence.v
coqc -R . ConLeche NestedGroupSubstitution.v
coqc -R . ConLeche NestedFrameCrest.v
coqc -R . ConLeche NestedSubstitutionReading.v
coqc -R . ConLeche StoredClassUniverse.v
coqc -R . ConLeche StoredNestKit.v
coqc -R . ConLeche NestedTelescopeSubstitution.v
coqc -R . ConLeche NestedFrameFields.v
coqc -R . ConLeche SourceNestedFields.v
coqc -R . ConLeche NestedGroupValuation.v
coqc -R . ConLeche StoredGroupValuation.v
coqc -R . ConLeche NestedFrozenFields.v
coqc -R . ConLeche SourceStoredNestedFields.v
coqc -R . ConLeche NestedFrozenLevels.v
coqc -R . ConLeche NestedParameterReading.v
coqc -R . ConLeche StoredNestedHole.v
coqc -R . ConLeche StoredNestedContext.v
coqc -R . ConLeche NestedSourceBindings.v
coqc -R . ConLeche StoredNestedBindings.v
coqc -R . ConLeche SourceStoredNestedCrest.v
coqc -R . ConLeche SourceStoredNestedConstructor.v
coqc -R . ConLeche SpinalInferenceInverse.v
coqc -R . ConLeche SourceSpinalFit.v
coqc -R . ConLeche SourceSpinalPrefix.v
coqc -R . ConLeche StoredParameterFit.v
coqc -R . ConLeche SourceStoredParameters.v
coqc -R . ConLeche ClassPinRuns.v
coqc -R . ConLeche SourceSelectedClassParameters.v
coqc -R . ConLeche NestedNodeInd.v
coqc -R . ConLeche NestedClassInd.v
coqc -R . ConLeche NestedNodeCalls.v
coqc -R . ConLeche NestedPresentedInd.v
coqc -R . ConLeche StoredClassFamily.v
coqc -R . ConLeche StoredClassNodeTie.v
coqc -R . ConLeche NestedTailSyntax.v
coqc -R . ConLeche NestedResultSyntax.v
coqc -R . ConLeche NestedResultReading.v
coqc -R . ConLeche NestedFrameResult.v
coqc -R . ConLeche StoredNestedResult.v
coqc -R . ConLeche NestedResultAgreement.v
coqc -R . ConLeche SourceNestedConstructorTransfer.v
coqc -R . ConLeche StoredPreservingDomains.v
coqc -R . ConLeche StoredPreservingN2.v
coqc -R . ConLeche StoredPreservingContainerN2.v
coqc -R . ConLeche StoredGroupMonotoneFrame.v
coqc -R . ConLeche StoredMixedGroup.v
coqc -R . ConLeche SourceTargetClasses.v
coqc -R . ConLeche StoredParameterBase.v
coqc -R . ConLeche SourceStoredFrame.v
coqc -R . ConLeche SourceTargetKeyFrame.v
coqc -R . ConLeche SourceSelectedClassFrame.v
coqc -R . ConLeche ClassParameterBindings.v
coqc -R . ConLeche ClassMajorBindings.v
coqc -R . ConLeche ClassReturnedProperties.v
coqc -R . ConLeche ClassGeneratedInputs.v
coqc -R . ConLeche SourceGeneratedClassFrame.v
coqc -R . ConLeche NestedGroupConstructorFacts.v
coqc -R . ConLeche StoredGroupConstructors.v
coqc -R . ConLeche NestedConstructorWalk.v
coqc -R . ConLeche StoredFrameLevels.v
coqc -R . ConLeche SourceNestedParameters.v
coqc -R . ConLeche NestedMonoMotive.v
coqc -R . ConLeche SourceNestedFrameParameters.v
coqc -R . ConLeche SourceNestedFrameComparison.v
coqc -R . ConLeche NestedTelescopeMono.v
coqc -R . ConLeche NestedFieldMono.v
coqc -R . ConLeche NestedContextPrefix.v
coqc -R . ConLeche SourcePreservingContainerLeaf.v
coqc -R . ConLeche SourceSelectedPreservingLeaf.v
coqc -R . ConLeche GeneratedParameterSatisfaction.v
coqc -R . ConLeche ClosedTelescopeDomains.v
coqc -R . ConLeche GeneratedRawPrefix.v
coqc -R . ConLeche SourceReturnedPrefix.v
coqc -R . ConLeche SourcePrefixClassFrame.v
coqc -R . ConLeche StoredNestedArity.v
coqc -R . ConLeche SourceNestedContainerMono.v
coqc -R . ConLeche NestedFrameMotive.v
coqc -R . ConLeche SourceNestedFrameCase.v
coqc -R . ConLeche NestedRootRestriction.v
coqc -R . ConLeche SourceNestedContainerCase.v
coqc -R . ConLeche SourceNestedMonotonicity.v
coqc -R . ConLeche SourceSignedNestedMono.v
coqc -R . ConLeche SourceCanonicalClasses.v
coqc -R . ConLeche SourceCanonicalPrefixFrame.v
coqc -R . ConLeche SourcePosTree.v
coqc -R . ConLeche SourceNodeReadback.v
coqc -R . ConLeche SourceNodeValuation.v
coqc -R . ConLeche SourceNodeList.v
coqc -R . ConLeche SourceNodeFrameTie.v
coqc -R . ConLeche SourceNodeMatch.v
coqc -R . ConLeche StoredJointAccess.v
coqc -R . ConLeche NestedAccMotive.v
coqc -R . ConLeche NestedFieldAcc.v
coqc -R . ConLeche NestedPiAcc.v
coqc -R . ConLeche NestedTelescopeAcc.v
coqc -R . ConLeche NestedTeleFields.v
coqc -R . ConLeche NestedTelescopeBounds.v
coqc -R . ConLeche NestedOrdinaryReadings.v
coqc -R . ConLeche StoredGroupSupport.v
coqc -R . ConLeche StoredJointSupport.v
coqc -R . ConLeche TelescopeDomainReading.v
coqc -R . ConLeche SourceNestedFieldDomains.v
coqc -R . ConLeche NestedSubstitutionDomains.v
coqc -R . ConLeche NestedFrameDomains.v
coqc -R . ConLeche NestedFrozenDomains.v
coqc -R . ConLeche StoredCanonicalDomains.v
coqc -R . ConLeche SourceStoredNestedDomains.v
coqc -R . ConLeche SourceStoredNestedBounds.v

coqchk -silent -o -R . ConLeche \
  ConLeche.Primitive \
  ConLeche.SetTheory \
  ConLeche.CoreBridge \
  ConLeche.ProjectionPoint \
  ConLeche.Family \
  ConLeche.Tuple \
  ConLeche.Sigma \
  ConLeche.GraphRec \
  ConLeche.Omega \
  ConLeche.NatModel \
  ConLeche.TaggedSum \
  ConLeche.Access \
  ConLeche.AccessReadings \
  ConLeche.AccessNested \
  ConLeche.AccessGroups \
  ConLeche.AccessParamGroup \
  ConLeche.Quotient \
  ConLeche.EqModel \
  ConLeche.Syntax \
  ConLeche.SyntaxEquality \
  ConLeche.LevelCompare \
  ConLeche.LevelCompareTests \
  ConLeche.BlockParts \
  ConLeche.CoreLiteralGuards \
  ConLeche.BlockInstall \
  ConLeche.BlockPositivity \
  ConLeche.BlockRecursor \
  ConLeche.BlockRecCheck \
  ConLeche.BlockTail \
  ConLeche.BlockRecursorFacts \
  ConLeche.OpenSyntaxFacts \
  ConLeche.BasisSyntax \
  ConLeche.CoreLiterals \
  ConLeche.IotaExecution \
  ConLeche.IotaRunFacts \
  ConLeche.MajorPreparation \
  ConLeche.SourceFrame \
  ConLeche.CoreNative \
  ConLeche.CoreReduction \
  ConLeche.ListInstantiation \
  ConLeche.CoreInference \
  ConLeche.PropRead \
  ConLeche.CoreCertificates \
  ConLeche.CoreDefEq \
  ConLeche.CoreKnot \
  ConLeche.CoreRigid \
  ConLeche.Denotes \
  ConLeche.Semantics \
  ConLeche.SpineModel \
  ConLeche.RecursorTransfer \
  ConLeche.PlainRule \
  ConLeche.BuiltinInterpretation \
  ConLeche.Kernel \
  ConLeche.LiteralSound \
  ConLeche.OpenTyping \
  ConLeche.SourceContext \
  ConLeche.IOGrade \
  ConLeche.IOSubstitution \
  ConLeche.SourceClaims \
  ConLeche.SourceIO \
  ConLeche.SourceReduction \
  ConLeche.SourceFull \
  ConLeche.SourceIOPi \
  ConLeche.SourceConstants \
  ConLeche.SourcePropPoint \
  ConLeche.SourceDefEq \
  ConLeche.SourceLambda \
  ConLeche.SourceQuick \
  ConLeche.SourcePropExecution \
  ConLeche.SourceBinder \
  ConLeche.SourceEta \
  ConLeche.SourceProjection \
  ConLeche.SourceWhnf \
  ConLeche.SourceDelta \
  ConLeche.SourceLiteral \
  ConLeche.SourceStuck \
  ConLeche.SourceCompare \
  ConLeche.SourceInfer \
  ConLeche.SourceInferIO \
  ConLeche.SourceOffset \
  ConLeche.SourceDeclaration \
  ConLeche.SourceArgument \
  ConLeche.SourceNative \
  ConLeche.NatOperationChecks \
  ConLeche.NatRecurrenceValues \
  ConLeche.NatOperationTyping \
  ConLeche.SourceCertificates \
  ConLeche.SourceKnot \
  ConLeche.SourceServices \
  ConLeche.HoleMono \
  ConLeche.TupleTower \
  ConLeche.IndexedCtor \
  ConLeche.IndexedCtorAccess \
  ConLeche.HoleAcc \
  ConLeche.TeleAcc \
  ConLeche.HoleFrame \
  ConLeche.HoleFitAcc \
  ConLeche.FlatPosDeriv \
  ConLeche.FlatPosMono \
  ConLeche.FlatPosAcc \
  ConLeche.BoundInvariant \
  ConLeche.FieldWalkFacts \
  ConLeche.FlatTeleAcc \
  ConLeche.FlatReading \
  ConLeche.NormalTeleAcc \
  ConLeche.U4Slots \
  ConLeche.FieldInvariants \
  ConLeche.CtorWalkFacts \
  ConLeche.CtorReturn \
  ConLeche.FlatBlockAccess \
  ConLeche.CtorDataExtraction \
  ConLeche.InductiveValues \
  ConLeche.FlatBlockValues \
  ConLeche.ReplacementReading \
  ConLeche.FreeReplacementReading \
  ConLeche.CrestReading \
  ConLeche.FormerReplacementReading \
  ConLeche.NormalTelescopeReading \
  ConLeche.ParameterReading \
  ConLeche.DeclaredCrestReading \
  ConLeche.ConstructorTypeReading \
  ConLeche.ConstructorReturnTyping \
  ConLeche.FlatBlockTyping \
  ConLeche.CtorCheckFacts \
  ConLeche.ReplacementSpines \
  ConLeche.ParameterSpines \
  ConLeche.CrestReturnFacts \
  ConLeche.BlockHoleFacts \
  ConLeche.AcceptedCtorReturn \
  ConLeche.FlatConstructorInstall \
  ConLeche.BlockParameterValues \
  ConLeche.CurriedConstructorInstall \
  ConLeche.CurriedFormerInstall \
  ConLeche.Frontend \
  ConLeche.ScanTypes \
  ConLeche.Scan \
  ConLeche.ExportC \
  ConLeche.ScanTests \
  ConLeche.EnvExtend \
  ConLeche.InductiveValueTransfer \
  ConLeche.ResolvedReading \
  ConLeche.CurriedValueTransfer \
  ConLeche.ReadNameSupport \
  ConLeche.ResolvedBlockValues \
  ConLeche.FormerEnvInstall \
  ConLeche.ConstructorEnvInstall \
  ConLeche.EnvironmentGrowth \
  ConLeche.GrowingReading \
  ConLeche.FormerCheckFacts \
  ConLeche.FormerBlockInstall \
  ConLeche.AcceptedFormerInstall \
  ConLeche.DeclaredValueLevels \
  ConLeche.AssignedFormerApplications \
  ConLeche.ConstructorGroupFacts \
  ConLeche.ConstructorGroupInstall \
  ConLeche.DatumDeclaredLevels \
  ConLeche.ConstructorBatchInstall \
  ConLeche.ConstructorBatchFacts \
  ConLeche.UnionRec \
  ConLeche.ConstructorDecoding \
  ConLeche.IndexedFitMono \
  ConLeche.IndexedGraphRec \
  ConLeche.FieldPrefixTyping \
  ConLeche.RecursiveLeaf \
  ConLeche.DirectRecursiveCalls \
  ConLeche.FlatFieldTelescope \
  ConLeche.TelescopeRecursiveCalls \
  ConLeche.RecursiveHypothesis \
  ConLeche.RecursiveMinor \
  ConLeche.FlatRecursor \
  ConLeche.OpenTelescopeReading \
  ConLeche.GeneratedLambdaReading \
  ConLeche.GeneratedIHReading \
  ConLeche.SourceCapabilities \
  ConLeche.SourceValues \
  ConLeche.SourceScopes \
  ConLeche.NatOperationInstall \
  ConLeche.NatInstall \
  ConLeche.KernelMonotone \
  ConLeche.NatIota \
  ConLeche.NatIotaExecution \
  ConLeche.QuotSignatures \
  ConLeche.QuotInterpretation \
  ConLeche.QuotInstall \
  ConLeche.QuotIota \
  ConLeche.QuotIotaSound \
  ConLeche.QuotIotaExecution \
  ConLeche.EqInterpretation \
  ConLeche.EqInstall \
  ConLeche.ZeroInstall \
  ConLeche.BasisTests \
  ConLeche.GrowingModels \
  ConLeche.MainTheorem \
  ConLeche.NatAfterDeclarations \
  ConLeche.QuotAfterDeclarations \
  ConLeche.CoreMainTheorem \
  ConLeche.ExportCapstone \
  ConLeche.Tests \
  ConLeche.TupleProjection \
  ConLeche.IndexUniverse \
  ConLeche.CurriedIndexRecursor \
  ConLeche.ClassMajorFacts \
  ConLeche.FlatStateTable \
  ConLeche.FlatRecordedData \
  ConLeche.ClassCtorFacts \
  ConLeche.RestoredCtorReading \
  ConLeche.NatRecurrenceGround \
  ConLeche.NatSubstitution \
  ConLeche.NatEquationContext \
  ConLeche.NatEquationTyping \
  ConLeche.NatEquationFragment \
  ConLeche.NatEquationInstall \
  ConLeche.NatEquationLaws \
  ConLeche.NatOperationGrowth \
  ConLeche.NatEquationInvariant \
  ConLeche.SourceCertifiedNat \
  ConLeche.ClassFieldFacts \
  ConLeche.ClassReadBounds \
  ConLeche.ClassFieldBounds \
  ConLeche.ClassMemberTargets \
  ConLeche.RestoredTelescopeSyntax \
  ConLeche.NatWfChecks \
  ConLeche.NatWfRunFacts \
  ConLeche.SourceCheckedTerm \
  ConLeche.NatDefinitionStage \
  ConLeche.NatWfSubstitution \
  ConLeche.NatWfCertificate \
  ConLeche.RestoredTelescopeReading \
  ConLeche.RecordedFieldReading \
  ConLeche.RestoredRecursivePath \
  ConLeche.RecursivePathCount \
  ConLeche.RestoredFieldPaths \
  ConLeche.CheckedRecursivePaths \
  ConLeche.RecursiveImageFrames \
  ConLeche.NatWfTyping \
  ConLeche.NatWfStatements \
  ConLeche.NatWfEquality \
  ConLeche.NatWfFrames \
  ConLeche.NatWfContext \
  ConLeche.NatWfApplied \
  ConLeche.NatWfInstallation \
  ConLeche.OrdinaryRestoration \
  ConLeche.GeneratedSlotKinds \
  ConLeche.GeneratedSlotList \
  ConLeche.GeneratedSlotTargets \
  ConLeche.GeneratedSlotModel \
  ConLeche.ClassOwnMetadata \
  ConLeche.RecursiveIndexReading \
  ConLeche.MotiveSlotFacts \
  ConLeche.GeneratedMotiveReading \
  ConLeche.GeneratedPrefixValues \
  ConLeche.MinorSlotFacts \
  ConLeche.GeneratedMinorReading \
  ConLeche.GeneratedPrefixReading \
  ConLeche.NatWfClauses \
  ConLeche.NatWfAccepted \
  ConLeche.NatWfValueClauses \
  ConLeche.NatWfInvariant \
  ConLeche.NatCertifiedDefinition \
  ConLeche.NatWfGroundContext \
  ConLeche.TelescopeFunctionReading \
  ConLeche.RestoredPathDomains \
  ConLeche.GeneratedIHTypeReading \
  ConLeche.GeneratedIHValueReading \
  ConLeche.NatWfDivMod \
  ConLeche.NatWfGcdShift \
  ConLeche.NatBitRecurrences \
  ConLeche.NatWfBits \
  ConLeche.NatWfGround \
  ConLeche.RecursiveIndexFit \
  ConLeche.RecursiveSlotModel \
  ConLeche.GeneratedSlotReading \
  ConLeche.FlatRecursorValue \
  ConLeche.CurriedBlockRecursor \
  ConLeche.GraphRecTransfer \
  ConLeche.SourceIotaCertificates \
  ConLeche.TelescopeSubstitution \
  ConLeche.SourceIotaTeleFit \
  ConLeche.SourceQuotCertificates \
  ConLeche.SourceSpines \
  ConLeche.SourceQuotExecution \
  ConLeche.SourceQuotSpines \
  ConLeche.SourceQuotReduction \
  ConLeche.SourceQuotIndReduction \
  ConLeche.RecursivePathSupport \
  ConLeche.RecursorValueTransfer \
  ConLeche.CurriedRecursorTransfer \
  ConLeche.RecursorReadingInvariance \
  ConLeche.AssignedRecursorReading \
  ConLeche.RecursorValueLevels \
  ConLeche.GeneratedRecursorTypeReading \
  ConLeche.SpecializedTelescopeDomains \
  ConLeche.SourceIdentitySpines \
  ConLeche.SourceIdentityUnwrap \
  ConLeche.PropReadInstantiation \
  ConLeche.PropReadOpening \
  ConLeche.PropReadLevels \
  ConLeche.SourceTypeFormer \
  ConLeche.SourceTypeSortHead \
  ConLeche.SourceTypeSort \
  ConLeche.SourceLevelSupport \
  ConLeche.SourceFastHead \
  ConLeche.SourceFastPoint \
  ConLeche.GeneratedMajorReading \
  ConLeche.GeneratedMotiveTyping \
  ConLeche.PrefixParameterValues \
  ConLeche.ParameterContextBridge \
  ConLeche.ParameterComparison \
  ConLeche.AcceptedParameterFit \
  ConLeche.SpecializedTelescopeReading \
  ConLeche.StoredRecursorType \
  ConLeche.SourceCertifiedKnot \
  ConLeche.SourceNativeCertifiedKnot \
  ConLeche.SourceScopeAllowed \
  ConLeche.SourceMajorPoint \
  ConLeche.SourceMajorPreparation \
  ConLeche.SourceMajorVerified \
  ConLeche.SourceQuotPreparedExecution \
  ConLeche.SourceCertifiedSpine \
  ConLeche.SourceQuotCertificateSpine \
  ConLeche.SourceQuotPreparedValue \
  ConLeche.SourceQuotPreparedReduction \
  ConLeche.SourceQuotKnotReduction \
  ConLeche.NormalTelescopeDomains \
  ConLeche.ReplacementDomainReading \
  ConLeche.DeclaredFieldDomains \
  ConLeche.ConstructorFieldDomains \
  ConLeche.GeneratedMinorSlotReading \
  ConLeche.MinorArrowReading \
  ConLeche.GeneratedMinorTypeReading \
  ConLeche.SourceQuotIndPreparedReduction \
  ConLeche.SourceHereditaryKnot \
  ConLeche.SourceNativeHereditaryKnot \
  ConLeche.SourceQuotRunShapes \
  ConLeche.SourceQuotDispatch \
  ConLeche.SourceNatReduction \
  ConLeche.SourceArgumentReduction \
  ConLeche.SourceNatMajor \
  ConLeche.SourceNatPreparedExecution \
  ConLeche.SourceNatKnotReduction \
  ConLeche.ParameterResultReading \
  ConLeche.CrestResultReading \
  ConLeche.AssignedConstructorApplications \
  ConLeche.GeneratedMinorConclusion \
  ConLeche.ConstructorResultAgreement \
  ConLeche.EqIotaValues \
  ConLeche.EqIotaReduction \
  ConLeche.SourceEqExecution \
  ConLeche.SourceEqReduction \
  ConLeche.SourceEmptyIota \
  ConLeche.SourceBasisEnvironment \
  ConLeche.SourceBasisRestrictions \
  ConLeche.SourceBasisIota \
  ConLeche.SourceBasisKnot \
  ConLeche.SourceBasisCapstone \
  ConLeche.ClassMotiveOrder \
  ConLeche.GeneratedMinorScopes \
  ConLeche.GeneratedMinorModel \
  ConLeche.ConstructorParameterFit \
  ConLeche.AcceptedMinorReadings \
  ConLeche.SourceOrdinaryShape \
  ConLeche.SourceReservedStructures \
  ConLeche.SourceOrdinaryIota \
  ConLeche.SourceOrdinaryKnot \
  ConLeche.SourceOrdinaryInvariant \
  ConLeche.SourceOrdinaryTrace \
  ConLeche.GeneratedMinorResolution \
  ConLeche.MinorTypeTransfer \
  ConLeche.RecordedMinorResolution \
  ConLeche.GrowingMinorTypeReading \
  ConLeche.GrowingMinorConclusion \
  ConLeche.GrowingMinorIndices \
  ConLeche.BlockFormerLookups \
  ConLeche.MinorDeclarationSupport \
  ConLeche.GrowingMinorModel \
  ConLeche.SourceBasisStage \
  ConLeche.SourceBasisFacts \
  ConLeche.SourceBasisPreservation \
  ConLeche.SourcePartialIota \
  ConLeche.SourcePartialKnot \
  ConLeche.SourcePartialInvariant \
  ConLeche.SourcePartialTrace \
  ConLeche.FrozenConstructorApplications \
  ConLeche.FrozenBlockParameters \
  ConLeche.InstalledMinorConstructor \
  ConLeche.FrozenBlockRecursor \
  ConLeche.FrozenFormerReading \
  ConLeche.GrowingMotiveTyping \
  ConLeche.GrowingStoredRecursorType \
  ConLeche.AcceptedPrefixParameters \
  ConLeche.SourceCanon \
  ConLeche.SourcePins \
  ConLeche.SourceInductiveStage \
  ConLeche.SourceAxiomPins \
  ConLeche.SourceTrustStage \
  ConLeche.SourceCheckDecl \
  ConLeche.SourceBasicAcceptance \
  ConLeche.FrozenRecursorTransfer \
  ConLeche.FrozenRecursorInvariance \
  ConLeche.AssignedFrozenRecursorReading \
  ConLeche.PrefixRestoration \
  ConLeche.AcceptedMinorFrames \
  ConLeche.GrowingSlotKinds \
  ConLeche.GrowingSlotList \
  ConLeche.GrowingSlotModel \
  ConLeche.BlockPrefixPositions \
  ConLeche.BlockPrefixBindings \
  ConLeche.SourceFoldFalse \
  ConLeche.SourceCheckerSplit \
  ConLeche.SourceIndex \
  ConLeche.SourceIndexPrefix \
  ConLeche.SourcePrepareFront \
  ConLeche.SourceFresh \
  ConLeche.SourceTrustCompilerModel \
  ConLeche.AcceptedSelectedMinor \
  ConLeche.AcceptedFormerDomains \
  ConLeche.InstalledFormerReading \
  ConLeche.AcceptedMotiveRange \
  ConLeche.SourceIdentityCertificate \
  ConLeche.SourceReduceCertificate \
  ConLeche.SourceOfReduceModel \
  ConLeche.SourceReduceInvariant \
  ConLeche.SourceAxiomInvariant \
  ConLeche.SourceTrustedAxiom \
  ConLeche.SourceTrackedBasis \
  ConLeche.SourceTrackedValues \
  ConLeche.SourceTrustedAcceptance \
  ConLeche.AcceptedRecursorStages \
  ConLeche.AcceptedMotiveModel \
  ConLeche.RecordedMinorSelection \
  ConLeche.AcceptedPrefixApplications \
  ConLeche.StagedSlotModel \
  ConLeche.AcceptedMinorModel \
  ConLeche.FiniteSlotConstruction \
  ConLeche.ConstructedBlockRecursor \
  ConLeche.GeneratedDeclarationTyping \
  ConLeche.SourcePropextValues \
  ConLeche.SourcePropextModel \
  ConLeche.SourceChoiceValues \
  ConLeche.SourceChoiceModel \
  ConLeche.SourceAxiomSemantic \
  ConLeche.SourcePinnedAxioms \
  ConLeche.SourceAllAxioms \
  ConLeche.SourceDeclarationAcceptance \
  ConLeche.SourceUsedConstants \
  ConLeche.SourceHoistWalk \
  ConLeche.SourceHoistIndex \
  ConLeche.SourceHoistTargets \
  ConLeche.SourceHoistSort \
  ConLeche.SourcePreparation \
  ConLeche.SourcePreparedFold \
  ConLeche.CheckedSlotCounts \
  ConLeche.AcceptedSlotConstruction \
  ConLeche.FiniteAcceptedSlots \
  ConLeche.NamedBlockRecursor \
  ConLeche.ConstructedNamedRecursor \
  ConLeche.RecursorBatchFacts \
  ConLeche.RecursorBatchInstall \
  ConLeche.ConstructedRecursorBatch \
  ConLeche.SourceBytePipeline \
  ConLeche.CachedMap \
  ConLeche.CachedState \
  ConLeche.CachedMemo \
  ConLeche.CachedStored \
  ConLeche.CachedLevels \
  ConLeche.CachedBulk \
  ConLeche.CachedGuards \
  ConLeche.GrowingTelescopeFunction \
  ConLeche.GrowingIHValueReading \
  ConLeche.GrowingSlotReading \
  ConLeche.GeneratedRuleSlotReading \
  ConLeche.GeneratedRuleValues \
  ConLeche.GeneratedRuleRuntime \
  ConLeche.GeneratedRecursorLevels \
  ConLeche.RecursorNameSelection \
  ConLeche.InstalledRecursorReading \
  ConLeche.InstalledRuleHypotheses \
  ConLeche.GeneratedRuleScopes \
  ConLeche.GeneratedRuleApplication \
  ConLeche.GeneratedRuleDomains \
  ConLeche.InstalledRuleRHS \
  ConLeche.CachedEntry \
  ConLeche.CachedInvariant \
  ConLeche.CachedLevelSubstitution \
  ConLeche.CachedHitSound \
  ConLeche.ResultRefinement \
  ConLeche.IotaRefinement \
  ConLeche.MajorRefinement \
  ConLeche.ReductionRefinement \
  ConLeche.InferenceRefinement \
  ConLeche.CertificateRefinement \
  ConLeche.EqualityRefinement \
  ConLeche.CoreFuelMonotonicity \
  ConLeche.FueledComputations \
  ConLeche.CachedSimulation \
  ConLeche.AcceptedGraphRule \
  ConLeche.GeneratedPrefixClosed \
  ConLeche.ClassInputClosed \
  ConLeche.FlatTableClosed \
  ConLeche.AcceptedPrefixScope \
  ConLeche.InductiveStageScopes \
  ConLeche.AcceptedFlatPrefixScope \
  ConLeche.CachedStoredEffects \
  ConLeche.CachedSyntaxEffects \
  ConLeche.CachedPrimitiveSyntax \
  ConLeche.CachedCoreCalls \
  ConLeche.BulkFold \
  ConLeche.CachedTelescopeSyntax \
  ConLeche.CachedReverseBulk \
  ConLeche.SpinalInference \
  ConLeche.CachedFramedCalls \
  ConLeche.AcceptedConstructorGraph \
  ConLeche.PositiveConstructorDecode \
  ConLeche.InstalledRuleSelection \
  ConLeche.InstalledRecursorEntry \
  ConLeche.AcceptedInstalledRule \
  ConLeche.SemanticTelescopeSpine \
  ConLeche.CachedInferenceSpine \
  ConLeche.CachedSpineSimulation \
  ConLeche.BinderAbstraction \
  ConLeche.BinderInference \
  ConLeche.PiBinderInference \
  ConLeche.CachedBinderInference \
  ConLeche.CachedBinderSimulation \
  ConLeche.CachedIndexedInference \
  ConLeche.CachedBinderFront \
  ConLeche.CachedInferenceBody \
  ConLeche.AcceptedSpinalRule \
  ConLeche.ConstructorApplicationShape \
  ConLeche.PositiveCarrierShape \
  ConLeche.AcceptedConstructorRule \
  ConLeche.SignatureReading \
  ConLeche.BareRecursorModel \
  ConLeche.CheckedRuleTyping \
  ConLeche.TypedLambdaSpine \
  ConLeche.GeneratedRuleSpine \
  ConLeche.InstalledRuleSpine \
  ConLeche.AcceptedRuleSpine \
  ConLeche.AcceptedRuleContract \
  ConLeche.AcceptedRuleReduction \
  ConLeche.CachedInferenceAdapters \
  ConLeche.CachedInferenceSimulation \
  ConLeche.SpinalReduction \
  ConLeche.SpinalReductionSplit \
  ConLeche.SpinalReductionSound \
  ConLeche.SpinalCoreLoop \
  ConLeche.CachedReductionSyntax \
  ConLeche.CachedIotaLists \
  ConLeche.CachedIotaCertificates \
  ConLeche.CachedNative \
  ConLeche.CachedLiteralReduction \
  ConLeche.CachedProjectionReduction \
  ConLeche.ConstructorInstanceShape \
  ConLeche.AcceptedInstanceRule \
  ConLeche.AcceptedRuleLayout \
  ConLeche.UniverseRuleReading \
  ConLeche.StoredRuleScopes \
  ConLeche.AcceptedUniverseRule \
  ConLeche.AcceptedUniverseReduction \
  ConLeche.FrozenTypeResult \
  ConLeche.AcceptedPropRecursor \
  ConLeche.AcceptedRegimeReduction \
  ConLeche.StoredRuleMetadata \
  ConLeche.AcceptedMetadataReduction \
  ConLeche.StoredRuleSelection \
  ConLeche.AcceptedSelectedReduction \
  ConLeche.AcceptedPreparedReduction \
  ConLeche.NonpointRule \
  ConLeche.AcceptedPersistentRule \
  ConLeche.NonpointRuleSource \
  ConLeche.AcceptedSourceRule \
  ConLeche.AcceptedSourcePrepared \
  ConLeche.CachedProofIrrelevance \
  ConLeche.CachedFabrication \
  ConLeche.CachedMajorGuards \
  ConLeche.CachedMajorTypes \
  ConLeche.CachedMajorBranches \
  ConLeche.CachedMajorConversion \
  ConLeche.CachedMajorPreparation \
  ConLeche.CachedFireCheck \
  ConLeche.CachedStoredFrames \
  ConLeche.CachedIotaPrepared \
  ConLeche.CachedIotaReduction \
  ConLeche.CachedIotaFrames \
  ConLeche.CachedSpinalReduction \
  ConLeche.CachedProjectionFrames \
  ConLeche.CachedCoreStep \
  ConLeche.CachedCoreLoop \
  ConLeche.NonpointMajor \
  ConLeche.AcceptedMajorLaw \
  ConLeche.AcceptedSourceIota \
  ConLeche.OrdinaryIotaInstance \
  ConLeche.OrdinaryIotaExecution \
  ConLeche.AcceptedIotaInstance \
  ConLeche.StoredNestedPins \
  ConLeche.StoredRecursorLayout \
  ConLeche.StoredRulesScopeInstall \
  ConLeche.SingletonConstructorDecode \
  ConLeche.SingletonFlatRecursor \
  ConLeche.SingletonRecursorValue \
  ConLeche.CachedNormalFrames \
  ConLeche.CachedNormalLoop \
  ConLeche.CachedEqualityBasics \
  ConLeche.CachedLambdaInner \
  ConLeche.CachedOpenedComparison \
  ConLeche.CachedLambdaEquality \
  ConLeche.CachedQuickEquality \
  ConLeche.CachedStructureBody \
  ConLeche.CachedStructureCertificates \
  ConLeche.CachedEtaCertificate \
  ConLeche.CachedAlternatives \
  ConLeche.CachedStuckCertificates \
  ConLeche.CachedPropRead \
  ConLeche.CachedPropositionCertificate \
  ConLeche.StoredRhsScopeInstall \
  ConLeche.IndexedSingletonFields \
  ConLeche.SingletonFieldChecks \
  ConLeche.IndexedSingletonDecode \
  ConLeche.IndexedSingletonFlatRecursor \
  ConLeche.IndexedSingletonRecursorValue \
  ConLeche.OpenFieldContext \
  ConLeche.CheckedSingletonDomains \
  ConLeche.SingletonIndexTransport \
  ConLeche.SingletonDomainTransport \
  ConLeche.OpenTelescopeContext \
  ConLeche.LargeEliminationGuard \
  ConLeche.RetainedIndexFit \
  ConLeche.CheckedZeroDomains \
  ConLeche.AcceptedSingletonFields \
  ConLeche.CachedDeltaBranches \
  ConLeche.CachedDeltaStep \
  ConLeche.CachedLazyNative \
  ConLeche.CachedLazyLoop \
  ConLeche.CachedLazyProjection \
  ConLeche.CachedCongruence \
  ConLeche.CachedStuckEquality \
  ConLeche.CachedPairNormalization \
  ConLeche.CachedEqualityTail \
  ConLeche.CachedQuickFallback \
  ConLeche.CachedEqualityBody \
  ConLeche.CachedExecutable \
  ConLeche.SourceShift \
  ConLeche.SourceShiftFrames \
  ConLeche.LargeConstructorGroups \
  ConLeche.AcceptedSingletonConditions \
  ConLeche.SingletonFrozenRecursor \
  ConLeche.AcceptedSingletonPrefix \
  ConLeche.AcceptedLargeGraph \
  ConLeche.NamedLargeRecursor \
  ConLeche.LargeRecursorBatch \
  ConLeche.ConstructedLargeBatch \
  ConLeche.SourceShiftGuards \
  ConLeche.SourceShiftProp \
  ConLeche.SourceShiftReduction \
  ConLeche.SourceShiftCalls \
  ConLeche.SourceShiftProofIrrelevance \
  ConLeche.SourceShiftBulk \
  ConLeche.SourceShiftInferenceGuards \
  ConLeche.SourceShiftInference \
  ConLeche.SourceShiftLists \
  ConLeche.SourceShiftStructure \
  ConLeche.SourceShiftEta \
  ConLeche.SourceShiftLambda \
  ConLeche.SourceShiftQuick \
  ConLeche.SourceBindingContext \
  ConLeche.SourceVariableBindings \
  ConLeche.SourceOpenBindings \
  ConLeche.CrestBindingSyntax \
  ConLeche.HoleBindingSyntax \
  ConLeche.OpenCanonicalContext \
  ConLeche.ParameterSubstitutionTyping \
  ConLeche.SourceHoleSatisfaction \
  ConLeche.MemberHoleAnnotations \
  ConLeche.MemberHoleContext \
  ConLeche.FormerLookupFacts \
  ConLeche.AcceptedHoleContext \
  ConLeche.AcceptedCrestGrading \
  ConLeche.NormalSourceFrames \
  ConLeche.NormalSourceTyping \
  ConLeche.CheckedUniverseDomains \
  ConLeche.RetainedFieldBounds \
  ConLeche.AbsoluteFieldChecks \
  ConLeche.AcceptedCrestContext \
  ConLeche.AcceptedFieldBounds \
  ConLeche.SourceShiftDelta \
  ConLeche.SourceShiftNative \
  ConLeche.SourceShiftLazy \
  ConLeche.SourceShiftProjection \
  ConLeche.SourceShiftLazyProjection \
  ConLeche.SourceShiftStuck \
  ConLeche.SourceShiftEqualityBody \
  ConLeche.SourceShiftNormal \
  ConLeche.SourceShiftFabrication \
  ConLeche.SourceShiftMajorBranches \
  ConLeche.SourceShiftMajorConversion \
  ConLeche.SourceShiftMajorPreparation \
  ConLeche.SourceShiftIotaLists \
  ConLeche.SourceShiftFireCheck \
  ConLeche.SourceShiftIota \
  ConLeche.SourceShiftCoreBody \
  ConLeche.SourceBulkFrames \
  ConLeche.SourceProjectionFrames \
  ConLeche.SourceInferenceFrames \
  ConLeche.SourceKnotShift \
  ConLeche.SourceKnotDepth \
  ConLeche.RecordedConstructorChecks \
  ConLeche.CheckedConstructorConditions \
  ConLeche.CheckedLargeGraph \
  ConLeche.ConstructedCheckedBatch \
  ConLeche.CheckedIndexSorts \
  ConLeche.IndexOpening \
  ConLeche.CheckedIndexBounds \
  ConLeche.RestrictedIndexBounds \
  ConLeche.AcceptedIndexBounds \
  ConLeche.SourceIndexedGraph \
  ConLeche.ConstructedIndexedBatch \
  ConLeche.BlockProjectionScopes \
  ConLeche.AcceptedParameterCoherence \
  ConLeche.ParameterHoleContext \
  ConLeche.ConstructorHoleContext \
  ConLeche.ParameterCrestConditions \
  ConLeche.ConstructorStageConditions \
  ConLeche.ConstructedConstructorBatch \
  ConLeche.CachedMemoInvariant \
  ConLeche.CachedEagerSimulation \
  ConLeche.CachedKnotSimulation \
  ConLeche.CachedSound \
  ConLeche.CachedPartialScopes \
  ConLeche.CachedFoundation \
  ConLeche.SourceResolveSyntax \
  ConLeche.SourceResolveLiteral \
  ConLeche.SourceResolveNative \
  ConLeche.SourceResolveInference \
  ConLeche.SourceResolveMajor \
  ConLeche.SourceResolveIota \
  ConLeche.SourceResolveReduction \
  ConLeche.SourceKnotResolution \
  ConLeche.SourceResolveCapabilities \
  ConLeche.CachedDeclarationChecks \
  ConLeche.CachedDeclarationSimulation \
  ConLeche.BlockShapeMetadata \
  ConLeche.AcceptedBlockMetadata \
  ConLeche.AcceptedDeclaredSupport \
  ConLeche.RecognizedConstructorBatch \
  ConLeche.FlatNameSupport \
  ConLeche.CrestNameSupport \
  ConLeche.AcceptedNameContext \
  ConLeche.DatumNameSupport \
  ConLeche.AcceptedReadSupport \
  ConLeche.ReadFormerApplications \
  ConLeche.SupportedConstructorBatch \
  ConLeche.CachedCheckedValues \
  ConLeche.CachedCheckedAcceptance \
  ConLeche.SourceResolveStored \
  ConLeche.CachedIndexedValues \
  ConLeche.CachedIndexedAcceptance \
  ConLeche.CachedPending \
  ConLeche.CachedInstallDriver \
  ConLeche.CachedBasisStage \
  ConLeche.CachedBasisAcceptance \
  ConLeche.CachedQuotientStage \
  ConLeche.CachedAxiomPins \
  ConLeche.CachedAxiomStage \
  ConLeche.CachedAxiomAcceptance \
  ConLeche.SourceIndexOverlay \
  ConLeche.CachedReduceCertificate \
  ConLeche.CachedReduceStage \
  ConLeche.CachedReduceAcceptance \
  ConLeche.CachedNatPins \
  ConLeche.CachedNatEquations \
  ConLeche.CachedWfPins \
  ConLeche.FormerLiteralSupport \
  ConLeche.ConstructedFormerStage \
  ConLeche.ConstructedConstructorStage \
  ConLeche.ConstructorReadSupport \
  ConLeche.TemporaryConstructorAbsence \
  ConLeche.TemporaryConstructorTargets \
  ConLeche.NullaryCarrier \
  ConLeche.HoleGapPreservation \
  ConLeche.SourceKnotGaps \
  ConLeche.NonrecursiveCrest \
  ConLeche.CachedWfChecks \
  ConLeche.CachedWfFrames \
  ConLeche.CachedWfMonotonicity \
  ConLeche.CachedWfSimulation \
  ConLeche.CachedWfVariants \
  ConLeche.CachedNatDefinitionStage \
  ConLeche.CachedNatAcceptance \
  ConLeche.CachedImmediate \
  ConLeche.CachedImmediateAcceptance \
  ConLeche.SourceEnvironmentPrefix \
  ConLeche.CachedImmediateGeometry \
  ConLeche.CachedInstallGeometry \
  ConLeche.SourceDeferredReassembly \
  ConLeche.CachedDeferredAcceptance \
  ConLeche.SourceDeclarationFuel \
  ConLeche.CachedPendingPreservation \
  ConLeche.CachedInstallCases \
  ConLeche.CachedTwoPhaseReplay \
  ConLeche.CachedStreamAcceptance \
  ConLeche.CachedBytePipeline \
  ConLeche.FlatFieldGaps \
  ConLeche.GapFieldReading \
  ConLeche.NonrecursiveOperator \
  ConLeche.AcceptedBlockFrames \
  ConLeche.AcceptedNonrecursivePrefix \
  ConLeche.AcceptedNonrecursiveData \
  ConLeche.UnitlikeFieldShape \
  ConLeche.SourceUnitlikeCarrier \
  ConLeche.UnitlikeIndexShape \
  ConLeche.SourceUnitlikeFormer \
  ConLeche.NamedUnitlikeFormer \
  ConLeche.SourceUnitCertificate \
  ConLeche.TemporarySyntaxScopes \
  ConLeche.ConstructedUnitTypes \
  ConLeche.UnitTypeInvariant \
  ConLeche.ConstructedUnitCertificate \
  ConLeche.CachedBlockOps \
  ConLeche.CachedBlockInstall \
  ConLeche.CachedBlockPositivity \
  ConLeche.CachedBlockRecCheck \
  ConLeche.CachedBlockTail \
  ConLeche.CachedConcreteFrontend \
  ConLeche.CachedBlockErasure \
  ConLeche.CachedBlockFormerErasure \
  ConLeche.CachedBlockConstructorErasure \
  ConLeche.CachedPositivityErasure \
  ConLeche.BlockLookupCongruence \
  ConLeche.CachedRecursorClassErasure \
  ConLeche.BasisRecursorDispatch \
  ConLeche.TemporaryBasisFacts \
  ConLeche.SourceUnitKnot \
  ConLeche.ConstructedTemporaryKnot \
  ConLeche.SourceFramedReading \
  ConLeche.SourceFlatAccessibility \
  ConLeche.SourceFlatReading \
  ConLeche.SourceFieldAccessibility \
  ConLeche.SourceFieldInvariants \
  ConLeche.SourceFlatBlockAccessibility \
  ConLeche.SourceTelescopeReading \
  ConLeche.SourceInductiveValues \
  ConLeche.SourceConstructorTyping \
  ConLeche.CachedRecursorGenerationErasure \
  ConLeche.CachedRecursorRulesErasure \
  ConLeche.CachedGenRecErasure \
  ConLeche.CachedBlockDriver \
  ConLeche.CachedMappedErasure \
  ConLeche.CachedFormerInstallErasure \
  ConLeche.CachedStoredBlockErasure \
  ConLeche.CachedBlockTailErasure \
  ConLeche.CachedBlockQueries \
  ConLeche.BlockStageRefinement \
  ConLeche.CachedFormerTelescopeSimulation \
  ConLeche.CachedFormerNormalization \
  ConLeche.CachedFormerChecks \
  ConLeche.CachedDomainSimulation \
  ConLeche.CachedFormerAgreement \
  ConLeche.CachedFormerInstallation \
  ConLeche.CachedBlockStatic \
  ConLeche.SourceFlatConstructorInstall \
  ConLeche.SourceCurriedConstructor \
  ConLeche.SourceConstructorAnnotations \
  ConLeche.SourceConstructorGroup \
  ConLeche.SourceConstructorBatch \
  ConLeche.SourceDeclaredSupport \
  ConLeche.SourceRetainedTyping \
  ConLeche.SourceRetainedBounds \
  ConLeche.SourceConstructorSizing \
  ConLeche.SourceSupportedConstructorBatch \
  ConLeche.SourceTemporaryResolve \
  ConLeche.SourceLiteralInputs \
  ConLeche.SourceDatumLiterals \
  ConLeche.SourceConstructorStage \
  ConLeche.CachedFieldFrames \
  ConLeche.CachedFieldSortSimulation \
  ConLeche.CachedGuardLists \
  ConLeche.CachedConstructorSimulation \
  ConLeche.CachedConstructorGroups \
  ConLeche.CachedIndexSortSimulation \
  ConLeche.CachedConstructorStatic \
  ConLeche.NestLookupContext \
  ConLeche.NestLookupWalk \
  ConLeche.NestLookupBlock \
  ConLeche.CachedBlockPassErasure \
  ConLeche.NestCrestFrames \
  ConLeche.NestContainerFrames \
  ConLeche.SourceFlatPassWitness \
  ConLeche.SourceFlatPassModel \
  ConLeche.SourceFieldPath \
  ConLeche.SourceGrowingSlots \
  ConLeche.SourceSlotConstruction \
  ConLeche.SourceFiniteSlots \
  ConLeche.SourceConstructorStored \
  ConLeche.SourceFieldPrefix \
  ConLeche.SourceTelescopeCalls \
  ConLeche.SourceRecursiveHypothesis \
  ConLeche.SourceRecursiveMinor \
  ConLeche.SourceFlatRecursor \
  ConLeche.SourceFlatRecursorValue \
  ConLeche.SourceFrozenRecursor \
  ConLeche.SourcePrefixConditions \
  ConLeche.SourceRecursiveIndexFit \
  ConLeche.SourceSlotModel \
  ConLeche.SourceGeneratedSlotReading \
  ConLeche.SourceMinorSlotReading \
  ConLeche.SourceTelescopeDomains \
  ConLeche.SourceConstructorDomains \
  ConLeche.SourceMinorReadings \
  ConLeche.SourceMinorFrames \
  ConLeche.SourceMinorReturn \
  ConLeche.SourceGrowingMinor \
  ConLeche.SourceSelectedMinor \
  ConLeche.SourceAcceptedMinorModel \
  ConLeche.SourceRecursorTargets \
  ConLeche.SourceFrozenInvariance \
  ConLeche.SourceNamedRecursor \
  ConLeche.SourceRecursorBatch \
  ConLeche.SourceConstructedRecursors \
  ConLeche.SourceCheckedRecursors \
  ConLeche.NestStoredConstructors \
  ConLeche.BlockPositivityRefinement \
  ConLeche.CachedNestFieldsSimulation \
  ConLeche.CachedNestConstructorsSimulation \
  ConLeche.NestContainerGeometry \
  ConLeche.CachedNestContainerSimulation \
  ConLeche.CachedNestPosSimulation \
  ConLeche.NestRootFrames \
  ConLeche.CachedNestRootSimulation \
  ConLeche.CachedAbsSortsSimulation \
  ConLeche.CachedBlockPositivitySimulation \
  ConLeche.CachedNestSeedsSimulation \
  ConLeche.NullaryConstructorTyping \
  ConLeche.SourceNullaryEta \
  ConLeche.NullaryEtaMetadata \
  ConLeche.SourceStructureKnot \
  ConLeche.ConstructorBasisFacts \
  ConLeche.ConstructedConstructorKnot \
  ConLeche.SourceRecursorStage \
  ConLeche.CanonicalParameterFrames \
  ConLeche.CachedPureEffects \
  ConLeche.ClassParameterFrames \
  ConLeche.CachedClassReadEffects \
  ConLeche.BlockClassRefinement \
  ConLeche.ClassMajorFrames \
  ConLeche.CachedClassPinsSimulation \
  ConLeche.CachedClassMajorsSimulation \
  ConLeche.CachedBlockClassesSimulation \
  ConLeche.BlockParameterFrames \
  ConLeche.ClassSeedFrames \
  ConLeche.BlockCheckedFrames \
  ConLeche.CachedBlockPassSimulation \
  ConLeche.SourceFlatTableClosed \
  ConLeche.SourceFlatPrefixScope \
  ConLeche.SourceRecursorWitness \
  ConLeche.SourceGeneratedRecursorStage \
  ConLeche.SourcePassClassWitness \
  ConLeche.SourceTableModel \
  ConLeche.SourceOwnTargets \
  ConLeche.SourceFlatBlockModel \
  ConLeche.ClassComparisonFrames \
  ConLeche.CachedClassComparisonSimulation \
  ConLeche.ClassOpenersFrames \
  ConLeche.BlockGeneratedRefinement \
  ConLeche.CachedClassNormalsSimulation \
  ConLeche.CachedClassFieldsSimulation \
  ConLeche.CachedClassConstructorsSimulation \
  ConLeche.CachedGeneratedTypesSimulation \
  ConLeche.CachedRuleQueries \
  ConLeche.CachedGeneratedRulesSimulation \
  ConLeche.CachedBareRecursorsStatic \
  ConLeche.CachedClassFormerEffects \
  ConLeche.CachedGeneratedStageSimulation \
  ConLeche.CachedMappedEffects \
  ConLeche.CachedTableEffects \
  ConLeche.BlockPassFrames \
  ConLeche.CachedBlockTailSimulation \
  ConLeche.BlockDriverRefinement \
  ConLeche.BlockStaticClosure \
  ConLeche.CachedBlockSimulation \
  ConLeche.SourceGeneralFuel \
  ConLeche.CachedGeneralImmediate \
  ConLeche.SourceStaticClosure \
  ConLeche.CachedConcreteSimulation \
  ConLeche.SourceGeneralPrefix \
  ConLeche.SourceFreshBatch \
  ConLeche.BlockInstallGeometry \
  ConLeche.BlockRecursorGeometry \
  ConLeche.BlockTableGeometry \
  ConLeche.SourceBlockGeometry \
  ConLeche.SourceDeferredStatic \
  ConLeche.CachedGeneralGeometry \
  ConLeche.CachedGeneralInstall \
  ConLeche.CachedGeneralDeferred \
  ConLeche.CachedGeneralReplay \
  ConLeche.CachedGeneralFrontend \
  ConLeche.SourceSingletonFields \
  ConLeche.SourceRetainedIndexFit \
  ConLeche.SourceSingletonConditions \
  ConLeche.SourceSingletonPrefix \
  ConLeche.SourceSingletonGraph \
  ConLeche.SourceSingletonValue \
  ConLeche.SourceSingletonFrozen \
  ConLeche.NestedClause \
  ConLeche.NestedRec \
  ConLeche.IndexedClause \
  ConLeche.SourceAcceptedLargeGraph \
  ConLeche.SourceNamedLargeRecursor \
  ConLeche.SourceLargeRecursorBatch \
  ConLeche.SourceConstructedLargeRecursors \
  ConLeche.SourceCheckedLargeRecursors \
  ConLeche.SourceLargeRecursorStage \
  ConLeche.SourceGeneratedLargeRecursorStage \
  ConLeche.SourceFlatEliminationModel \
  ConLeche.SourceProjectionSyntax \
  ConLeche.SourceBulkReading \
  ConLeche.SourceProjectionReading \
  ConLeche.SourceProjectionTypes \
  ConLeche.SourceProjectionTyping \
  ConLeche.SourceProjectionFields \
  ConLeche.SourceProjectionReduction \
  ConLeche.SourceModelExtension \
  ConLeche.SourceComparisonValues \
  ConLeche.SourceEtaValues \
  ConLeche.SourceStructureEta \
  ConLeche.SourceProjectionInferIO \
  ConLeche.SourceInstalledKnot \
  ConLeche.SourceProjectionInvariant \
  ConLeche.SourceEtaInvariant \
  ConLeche.SourceTablePresence \
  ConLeche.SourceDataInvariant \
  ConLeche.SourceInstalledResolution \
  ConLeche.SourceBasisResolution \
  ConLeche.NestedGraphRec \
  ConLeche.PropMajor \
  ConLeche.IotaPropWhen \
  ConLeche.BareRecursorFacts \
  ConLeche.SourceCertifiedConstant \
  ConLeche.SourceCertifiedResidual \
  ConLeche.SourceIotaIndexReading \
  ConLeche.ConstructorResidualSyntax \
  ConLeche.SourceGrowingSlotReading \
  ConLeche.SourceInstalledRecursorReading \
  ConLeche.SourceGeneratedRuleRuntime \
  ConLeche.SourceInstalledRuleHypotheses \
  ConLeche.SourceInstalledRuleRHS \
  ConLeche.SourcePositiveConstructorDecode \
  ConLeche.SourceInstalledRecursorEntry \
  ConLeche.SourceAcceptedInstalledRule \
  ConLeche.SourceRecursorEvidence \
  ConLeche.SourceBasisRecursorEvidence \
  ConLeche.SourceConstructorResidual \
  ConLeche.ValueSpineComparison \
  ConLeche.SourceActiveEta \
  ConLeche.NullaryConstructorValues \
  ConLeche.NullaryValueEta \
  ConLeche.StoredEtaLinks \
  ConLeche.SourceInstalledInvariant \
  ConLeche.SourceInstalledBasis \
  ConLeche.SourceInstalledValues \
  ConLeche.CachedInstalledFoundation \
  ConLeche.SourceFoundation \
  ConLeche.SourceInstalledBasisGrowth \
  ConLeche.SourceFoundationBasis \
  ConLeche.SourceFoundationValues \
  ConLeche.SourceFoundationAxioms \
  ConLeche.SourceInstalledReduce \
  ConLeche.SourceResolutionNames \
  ConLeche.SourceGeneratedResolution \
  ConLeche.SourceResolutionExtension \
  ConLeche.SourceResolutionTables \
  ConLeche.SourceResolutionRecursors \
  ConLeche.SourceResolutionStages \
  ConLeche.SourceBlockResolution \
  ConLeche.SourceConstructorFields \
  ConLeche.SourceTableFields \
  ConLeche.SourceConstructorArity \
  ConLeche.SourceTableOrigins \
  ConLeche.SourceTableSubstitution \
  ConLeche.SourceUnusedDenotation \
  ConLeche.SourceTemporaryData \
  ConLeche.GeneralTemporaryResolution \
  ConLeche.GeneralTemporaryKnot \
  ConLeche.ConstructorFieldValue \
  ConLeche.CertifiedTelescopeFields \
  ConLeche.SourceActiveKnot \
  ConLeche.NewNullaryEtaMetadata \
  ConLeche.ConstructorActiveEta \
  ConLeche.GeneralConstructorStage \
  ConLeche.GeneralConstructorKnot \
  ConLeche.GeneralRecursorStage \
  ConLeche.GeneralGeneratedRecursorStage \
  ConLeche.GeneralFlatEliminationModel \
  ConLeche.GeneralBlockConstruction \
  ConLeche.GeneralFlatConstruction \
  ConLeche.SourceCertifiedInstalledRule \
  ConLeche.SourceCarrierShape \
  ConLeche.SourceNullaryDecode \
  ConLeche.StoredKLinks \
  ConLeche.GeneralConstructedFields \
  ConLeche.GeneralBlockFields \
  ConLeche.SourceTableDomains \
  ConLeche.SourceTableParameters \
  ConLeche.SourceTableParameterFrame \
  ConLeche.SourceTableDomainFrame \
  ConLeche.SourceTableBodies \
  ConLeche.SourceProjectionGuards \
  ConLeche.SourceTableUnused \
  ConLeche.SourceRawFieldDomains \
  ConLeche.SourceRawTelescope \
  ConLeche.SourceTableSelected \
  ConLeche.SourceProjectionPayload \
  ConLeche.SourceFieldSortChecks \
  ConLeche.SourcePreservingLevels \
  ConLeche.SourceRawTelescopeGrowth \
  ConLeche.SourceRawFieldSorts \
  ConLeche.SourceProjectionZeroGuards \
  ConLeche.SourceProjectionInjection \
  ConLeche.SourceProjectionFieldPoints \
  ConLeche.SourceProjectionConstructor \
  ConLeche.SourceTableEntries \
  ConLeche.SourceStructureFormer \
  ConLeche.SourceStructureRows \
  ConLeche.SourceRawConstructorPayload \
  ConLeche.SourceLevelInstance \
  ConLeche.SourceStructureParameters \
  ConLeche.SourceStructurePresentation \
  ConLeche.KFieldShape \
  ConLeche.AcceptedKDecoder \
  ConLeche.SourceResidualType \
  ConLeche.SourceCaseThreeCerts \
  ConLeche.FittedParameterEquality \
  ConLeche.CheckedRuleK \
  ConLeche.FrozenTelescopeFit \
  ConLeche.FrozenCaseThreeCerts \
  ConLeche.SourceCaseThreeIndex \
  ConLeche.BareRecursorEvidence \
  ConLeche.RetagPrefixGrowth \
  ConLeche.BareRecursorGrowth \
  ConLeche.StoredLfpDatum \
  ConLeche.StoredLfpAccess \
  ConLeche.StoredContainerCoverage \
  ConLeche.StoredLfpTransport \
  ConLeche.BareRecursorCapabilities \
  ConLeche.BareRecursorData \
  ConLeche.StoredContainerGrowth \
  ConLeche.SourceIndexArgumentEquality \
  ConLeche.HoleCoordinateSupport \
  ConLeche.SatisfiedSpine \
  ConLeche.BareRecursorKnot \
  ConLeche.SourceBareRuleTyping \
  ConLeche.SourceKInstalledRule \
  ConLeche.SourceCheckedRecursorWitness \
  ConLeche.GeneralRecursorWitnessStage \
  ConLeche.GeneralGeneratedRecursorWitness \
  ConLeche.SourceInstalledRuleSpine \
  ConLeche.SourceCertifiedRuleSpine \
  ConLeche.SourceCoordinateSupport \
  ConLeche.FittedContext \
  ConLeche.SourceTableVisible \
  ConLeche.GeneralBlockReadings \
  ConLeche.GeneralBlockProjection \
  ConLeche.GeneralBlockUnits \
  ConLeche.GeneralBlockConstructorReading \
  ConLeche.GeneralBareRuleTyping \
  ConLeche.SourceCertifiedRuleContract \
  ConLeche.TelescopeContextTransfer \
  ConLeche.AcceptedParameterContexts \
  ConLeche.SourceCertifiedKRule \
  ConLeche.SourceInstantiatedRuleContract \
  ConLeche.PlainFireUniverse \
  ConLeche.DeclaredTelescopeFit \
  ConLeche.PlainCaseThreeFit \
  ConLeche.PlainFireParameters \
  ConLeche.SourceConstructorPayloadDomains \
  ConLeche.SourceRuntimeResultIndices \
  ConLeche.SourceIndexedFormer \
  ConLeche.SourceEtaRows \
  ConLeche.SourceTelescopeExtension \
  ConLeche.SourceStructureReconstruction \
  ConLeche.GeneralStructurePayload \
  ConLeche.GeneralBlockEtaTargets \
  ConLeche.GeneralBlockEta \
  ConLeche.SourceTablePresenceBatch \
  ConLeche.GeneralBlockTables \
  ConLeche.GeneralBlockData \
  ConLeche.SourceTelescopeFrames \
  ConLeche.SourceRetainedResultIndices \
  ConLeche.SourceFrozenResultIndices \
  ConLeche.SourceCertifiedPayload \
  ConLeche.SourceRuntimeRetainedIndices \
  ConLeche.SourceDeclaredValueAgreement \
  ConLeche.SourceResidualIndexFit \
  ConLeche.PlainCaseThreePayload \
  ConLeche.SourceCheckedIndexVector \
  ConLeche.SourceBlockConservative \
  ConLeche.SourceNativeExtension \
  ConLeche.GeneralBlockPreservation \
  ConLeche.GeneralBlockFoundation \
  ConLeche.GeneralBlockContainerNames \
  ConLeche.SourceContainerNames \
  ConLeche.StoredZeroFamily \
  ConLeche.SourceRetainedConstructor \
  ConLeche.SourceCaseThreeArguments \
  ConLeche.LfpMajorAgreement \
  ConLeche.GeneralEtaFabrication \
  ConLeche.GeneralBlockRecursorConstruction \
  ConLeche.GeneralFlatWitnessConstruction \
  ConLeche.PlainCaseThreeGraphFit \
  ConLeche.SourceZeroPresentations \
  ConLeche.StoredNatFibre \
  ConLeche.StoredUnaryFamily \
  ConLeche.StoredUnaryClause \
  ConLeche.StoredNatFits \
  ConLeche.StoredNatFamily \
  ConLeche.SourceNatPresentation \
  ConLeche.StoredEqFamily \
  ConLeche.StoredEqClause \
  ConLeche.SourceEqPresentation \
  ConLeche.StoredPresentationVisibility \
  ConLeche.SourceBasisStored \
  ConLeche.SourceEtaFabrication \
  ConLeche.GeneralEtaPreparation \
  ConLeche.GeneralBlockCheckedRecursors \
  ConLeche.GeneralFlatCheckedConstruction \
  ConLeche.GeneralBlockPrefixReading \
  ConLeche.StoredEtaSignature \
  ConLeche.SourcePassClasses \
  ConLeche.SourceNeverPropMajor \
  ConLeche.PlainNeverPropUniverse \
  ConLeche.StoredRuleOrigins \
  ConLeche.SourceMajorEtaPreparation \
  ConLeche.GeneralBlockRecursorRuns \
  ConLeche.GeneralOwnMajorPreparation \
  ConLeche.GeneralBlockRuleSupport \
  ConLeche.StoredPresentationAppend \
  ConLeche.SourceStoredBasisTransition \
  ConLeche.StoredCoverageTransport \
  ConLeche.SourceBasisCoverage \
  ConLeche.SourceStoredFoundation \
  ConLeche.SourceStoredOrdinary \
  ConLeche.SourceFoundationValuesGrowth \
  ConLeche.SourceStoredValues \
  ConLeche.SourceFoundationAxiomsGrowth \
  ConLeche.SourceStoredAxioms \
  ConLeche.SourceStoredImmediate \
  ConLeche.GeneralBlockGraphRule \
  ConLeche.GeneralBlockRuntimeHead \
  ConLeche.SourcePreparedRuleContext \
  ConLeche.SourceRecursorOrigins \
  ConLeche.GeneralBlockRecursorEvidence \
  ConLeche.GeneralBlockRuntimeFit \
  ConLeche.SourceRuntimeArguments \
  ConLeche.GeneralBlockCarrierFacts \
  ConLeche.GeneralBlockRuleSelection \
  ConLeche.StoredIndexedDatum \
  ConLeche.BoundedTowerProjection \
  ConLeche.IndexProjectionGuard \
  ConLeche.StoredIndexedFibre \
  ConLeche.StoredIndexedAccess \
  ConLeche.AcceptedParameterIndexBounds \
  ConLeche.StoredFieldsTyping \
  ConLeche.GeneralStoredParameters \
  ConLeche.GeneralStoredDatum \
  ConLeche.GeneralStoredIndices \
  ConLeche.GeneralStoredFieldReading \
  ConLeche.SourceNormalFieldTyping \
  ConLeche.StoredIndexedFrame \
  ConLeche.SourceCandidateIndexFit \
  ConLeche.GeneralStoredFields \
  ConLeche.GeneralStoredResultFit \
  ConLeche.IndexedFrameTransport \
  ConLeche.StoredIndexedCarrier \
  ConLeche.BoundedTelescopeFrames \
  ConLeche.GeneralStoredOperator \
  ConLeche.GeneralBlockCallFit \
  ConLeche.SourceConstructorInjection \
  ConLeche.GeneralBlockKStep \
  ConLeche.GeneralBlockRuleUniverse \
  ConLeche.SourceOwnRecursorEntries \
  ConLeche.GeneralBlockPositiveStep \
  ConLeche.GeneralBlockCaseThreeHeads \
  ConLeche.GeneralBlockCaseThreeFit \
  ConLeche.GeneralBlockCaseThreeStep \
  ConLeche.GeneralOwnRecursorEvidence \
  ConLeche.GeneralOwnBlockRecursors \
  ConLeche.GeneralFlatBlockFoundation \
  ConLeche.TupleGroup \
  ConLeche.StoredLfpGroup \
  ConLeche.StoredFormerSignature \
  ConLeche.FittedSpine \
  ConLeche.StoredContainerLeaf \
  ConLeche.StoredBasisSignatures \
  ConLeche.SourceContainerLeaf \
  ConLeche.SourceBasisSignatures \
  ConLeche.SourceFlatScope \
  ConLeche.SourceFlatFoundation \
  ConLeche.SourceFlatFalse \
  ConLeche.GeneralStoredSignature \
  ConLeche.StoredSignatureCoverage \
  ConLeche.NestGroupFacts \
  ConLeche.SourceFlatCached \
  ConLeche.BoundedBlockFrames \
  ConLeche.BoundedReadFields \
  ConLeche.GeneralStoredScopes \
  ConLeche.GeneralStoredValueFrames \
  ConLeche.GeneralStoredLeaf \
  ConLeche.GeneralStoredConstructorParams \
  ConLeche.GeneralStoredConstructorValue \
  ConLeche.GeneralStoredClause \
  ConLeche.CheckedContainerRows \
  ConLeche.GeneralStoredMetadata \
  ConLeche.GeneralStoredCoverage \
  ConLeche.GeneralStoredBlockFoundation \
  ConLeche.SourceStoredFlatFold \
  ConLeche.StoredFormerSyntax \
  ConLeche.SourceBasisFormerSyntax \
  ConLeche.StoredContainerGroup \
  ConLeche.TelescopeAgreement \
  ConLeche.NestedIndexSyntax \
  ConLeche.NestedIndexReading \
  ConLeche.NestedPosDeriv \
  ConLeche.StoredSyntaxDomains \
  ConLeche.SourceBasisSignatureCoverage \
  ConLeche.SourceBasisSyntaxCoverage \
  ConLeche.StoredBasisModelGrowth \
  ConLeche.GeneralStoredSyntax \
  ConLeche.StoredConstructorReading \
  ConLeche.StoredConstructorFacts \
  ConLeche.GeneralStoredCtorMetadata \
  ConLeche.CanonicalCrestSyntax \
  ConLeche.GeneralStoredCtorContext \
  ConLeche.CanonicalHoleSyntax \
  ConLeche.CanonicalHoleContext \
  ConLeche.GeneralStoredHoleContext \
  ConLeche.SourcePassUniform \
  ConLeche.GeneralStoredCtorCanonical \
  ConLeche.CanonicalCrestSupport \
  ConLeche.GeneralStoredCtorReading \
  ConLeche.SourceBasisCtorReading \
  ConLeche.StoredCtorCoverage \
  ConLeche.SourceBasisCtorCoverage \
  ConLeche.StoredFormerLevels \
  ConLeche.SourceSignedFoundation \
  ConLeche.SourceBasisLevels \
  ConLeche.SourceSignedBasis \
  ConLeche.SourceSignedOrdinary \
  ConLeche.SourceSignedValues \
  ConLeche.SourceSignedAxioms \
  ConLeche.NestedCacheFacts \
  ConLeche.NestedPosFacts \
  ConLeche.NestedPosFunctional \
  ConLeche.NestedPosRecords \
  ConLeche.TelescopeN2 \
  ConLeche.NestedFieldDerivation \
  ConLeche.NestedPosShape \
  ConLeche.SourceNestedReading \
  ConLeche.SourceNestedTelescope \
  ConLeche.StoredDerivedGroup \
  ConLeche.SourcePreludeBytes \
  ConLeche.SourcePreludeParse \
  ConLeche.SourcePreludeFrontend \
  ConLeche.SourceDefaultFrontend \
  ConLeche.SourcePreludeState \
  ConLeche.SourcePreludeFoundation \
  ConLeche.NestedConstructorDerivation \
  ConLeche.NestedFrameDerivation \
  ConLeche.NestedInstantiationDepth \
  ConLeche.NestedContainerDerivation \
  ConLeche.NestedOccurrenceDerivation \
  ConLeche.NestedRunDerivation \
  ConLeche.SourceDefaultFalse \
  ConLeche.GeneralStoredLevels \
  ConLeche.GeneralSignedBlockFoundation \
  ConLeche.SourceSignedFlatFold \
  ConLeche.SourceSignedCached \
  ConLeche.StoredInstantiatedDomains \
  ConLeche.SourceNestedRun \
  ConLeche.NestedRootContext \
  ConLeche.NestedRootDerivation \
  ConLeche.NestedSeedDerivation \
  ConLeche.ClassSeedLeaves \
  ConLeche.ClassSeedInputs \
  ConLeche.NestedPassDerivation \
  ConLeche.SourceNestedPass \
  ConLeche.TelescopeInstantiationShape \
  ConLeche.RawTelescopeN2 \
  ConLeche.StoredIndexN2 \
  ConLeche.StoredContainerN2 \
  ConLeche.SourceSignedPrelude \
  ConLeche.SourceSignedDefault \
  ConLeche.FormerOutsideLookup \
  ConLeche.StoredFormerContext \
  ConLeche.SourceSignedContext \
  ConLeche.ClassOutsideFacts \
  ConLeche.StoredClassTarget \
  ConLeche.StoredClassArity \
  ConLeche.SourceSignedClasses \
  ConLeche.TelescopeFamilyOrder \
  ConLeche.StoredContainerOrder \
  ConLeche.NestedHoleRelation \
  ConLeche.StoredGroupCoordinates \
  ConLeche.StoredGroupValues \
  ConLeche.NestedHolePositions \
  ConLeche.NestedAccessibilityRelation \
  ConLeche.StoredGroupArity \
  ConLeche.StoredGroupRelation \
  ConLeche.StoredHoleSupport \
  ConLeche.StoredCanonicalHole \
  ConLeche.StoredCanonicalContext \
  ConLeche.StoredCanonicalFields \
  ConLeche.StoredNestedClause \
  ConLeche.StoredFamilySelection \
  ConLeche.StoredClassSelection \
  ConLeche.StoredSelectedGroup \
  ConLeche.SourceSelectedClassLeaf \
  ConLeche.NestedSubstitutionSyntax \
  ConLeche.NestedCanonicalLevels \
  ConLeche.NestedReplacementCongruence \
  ConLeche.NestedGroupSubstitution \
  ConLeche.NestedFrameCrest \
  ConLeche.NestedSubstitutionReading \
  ConLeche.StoredClassUniverse \
  ConLeche.StoredNestKit \
  ConLeche.NestedTelescopeSubstitution \
  ConLeche.NestedFrameFields \
  ConLeche.SourceNestedFields \
  ConLeche.NestedGroupValuation \
  ConLeche.StoredGroupValuation \
  ConLeche.NestedFrozenFields \
  ConLeche.SourceStoredNestedFields \
  ConLeche.NestedFrozenLevels \
  ConLeche.NestedParameterReading \
  ConLeche.StoredNestedHole \
  ConLeche.StoredNestedContext \
  ConLeche.NestedSourceBindings \
  ConLeche.StoredNestedBindings \
  ConLeche.SourceStoredNestedCrest \
  ConLeche.SourceStoredNestedConstructor \
  ConLeche.SpinalInferenceInverse \
  ConLeche.SourceSpinalFit \
  ConLeche.SourceSpinalPrefix \
  ConLeche.StoredParameterFit \
  ConLeche.SourceStoredParameters \
  ConLeche.ClassPinRuns \
  ConLeche.SourceSelectedClassParameters \
  ConLeche.NestedNodeInd \
  ConLeche.NestedClassInd \
  ConLeche.NestedNodeCalls \
  ConLeche.NestedPresentedInd \
  ConLeche.StoredClassFamily \
  ConLeche.StoredClassNodeTie \
  ConLeche.NestedTailSyntax \
  ConLeche.NestedResultSyntax \
  ConLeche.NestedResultReading \
  ConLeche.NestedFrameResult \
  ConLeche.StoredNestedResult \
  ConLeche.NestedResultAgreement \
  ConLeche.SourceNestedConstructorTransfer \
  ConLeche.StoredPreservingDomains \
  ConLeche.StoredPreservingN2 \
  ConLeche.StoredPreservingContainerN2 \
  ConLeche.StoredGroupMonotoneFrame \
  ConLeche.StoredMixedGroup \
  ConLeche.SourceTargetClasses \
  ConLeche.StoredParameterBase \
  ConLeche.SourceStoredFrame \
  ConLeche.SourceTargetKeyFrame \
  ConLeche.SourceSelectedClassFrame \
  ConLeche.ClassParameterBindings \
  ConLeche.ClassMajorBindings \
  ConLeche.ClassReturnedProperties \
  ConLeche.ClassGeneratedInputs \
  ConLeche.SourceGeneratedClassFrame \
  ConLeche.NestedGroupConstructorFacts \
  ConLeche.StoredGroupConstructors \
  ConLeche.NestedConstructorWalk \
  ConLeche.StoredFrameLevels \
  ConLeche.SourceNestedParameters \
  ConLeche.NestedMonoMotive \
  ConLeche.SourceNestedFrameParameters \
  ConLeche.SourceNestedFrameComparison \
  ConLeche.NestedTelescopeMono \
  ConLeche.NestedFieldMono \
  ConLeche.NestedContextPrefix \
  ConLeche.SourcePreservingContainerLeaf \
  ConLeche.SourceSelectedPreservingLeaf \
  ConLeche.GeneratedParameterSatisfaction \
  ConLeche.ClosedTelescopeDomains \
  ConLeche.GeneratedRawPrefix \
  ConLeche.SourceReturnedPrefix \
  ConLeche.SourcePrefixClassFrame \
  ConLeche.StoredNestedArity \
  ConLeche.SourceNestedContainerMono \
  ConLeche.NestedFrameMotive \
  ConLeche.SourceNestedFrameCase \
  ConLeche.NestedRootRestriction \
  ConLeche.SourceNestedContainerCase \
  ConLeche.SourceNestedMonotonicity \
  ConLeche.SourceSignedNestedMono \
  ConLeche.SourceCanonicalClasses \
  ConLeche.SourceCanonicalPrefixFrame \
  ConLeche.SourcePosTree \
  ConLeche.SourceNodeReadback \
  ConLeche.SourceNodeValuation \
  ConLeche.SourceNodeList \
  ConLeche.SourceNodeFrameTie \
  ConLeche.SourceNodeMatch \
  ConLeche.StoredJointAccess \
  ConLeche.NestedAccMotive \
  ConLeche.NestedFieldAcc \
  ConLeche.NestedPiAcc \
  ConLeche.NestedTelescopeAcc \
  ConLeche.NestedTeleFields \
  ConLeche.NestedTelescopeBounds \
  ConLeche.NestedOrdinaryReadings \
  ConLeche.StoredGroupSupport \
  ConLeche.StoredJointSupport \
  ConLeche.TelescopeDomainReading \
  ConLeche.SourceNestedFieldDomains \
  ConLeche.NestedSubstitutionDomains \
  ConLeche.NestedFrameDomains \
  ConLeche.NestedFrozenDomains \
  ConLeche.StoredCanonicalDomains \
  ConLeche.SourceStoredNestedDomains \
  ConLeche.SourceStoredNestedBounds

echo "Rocq modules independently kernel-checked; upstream completion remains a separate obligation."
