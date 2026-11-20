(** Complete source structure/unit/proposition and lambda-eta equality
    certificates in the rich state monad. Alternatives execute in the exact
    source order and preserve every failed recursive diagnostic. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreCertificates MajorPreparation
 CachedMajorGuards CachedGuards CachedPropRead CachedAlternatives CachedStructureBody
 CachedStructureCertificates CachedPropositionCertificate CachedStuckCertificates CachedEtaCertificate
 SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticSyntax SourceDiagnosticIotaChecks
 SourceDiagnosticFire SourceDiagnosticRescueCalls.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourceDiagnosticStructures.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module X:=SourceDiagnosticSyntax.
Module I:=SourceDiagnosticIotaChecks.
Module F:=SourceDiagnosticRescueCalls.
Definition orElseI(first next:S.CheckCM bool):S.CheckCM bool:=S.bind first(fun ok=>if ok then S.ret true else next).
Fixpoint projNodesI T b ns:S.CheckCM(list Expr):=match ns with
  |[]=>S.ret[]|i::rest=>S.bind(projNodesI T b rest)(fun rs=>S.ret(EProj T i b::rs))end.
Definition etaWithI r fe d a b wtb:S.CheckCM bool:=match getAppFn a with
  |EConst c us=>match SourceIndex.find fe c with
    |Some(CICtor cvc cnP cnF)=>if length(getAppArgs a)=?cnP+cnF then match getAppFn wtb with
      |EConst T us'=>match SourceIndex.find fe T with
        |Some(CIInd cvT caps)=>if caps_eta caps&&Name_eqb(caps_etaCtor caps)c&&
          negb(Name_mem T reservedBasisNames)&&negb(Name_mem c reservedBasisNames)&&
          (length(getAppArgs wtb)=?caps_etaParams caps)&&(length us'=?length(cv_lparams cvT))&&
          CoreCertificates.namesEq(cv_lparams cvc)(cv_lparams cvT)&&CachedMajorGuards.towerSlotsAllF fe T(caps_etaFields caps)then
          S.bind(SourceDiagnosticFire.levelListI us us')(fun ul=>if ul then
          S.bind(I.defEqListI r d(firstn(caps_etaParams caps)(getAppArgs a))(getAppArgs wtb))(fun ps=>if ps then
          S.bind(projNodesI T b(seq 0(caps_etaFields caps)))(fun projs=>
            I.defEqListI r d(skipn(caps_etaParams caps)(getAppArgs a))projs)
          else S.ret false)else S.ret false)else S.ret false
        |_=>S.ret false end|_=>S.ret false end else S.ret false
    |_=>S.ret false end|_=>S.ret false end.
Definition etaI r fe d a b:S.CheckCM bool:=if CachedGuards.etaCtorShapeC fe a then
  S.bind(F.typeI r d b)(etaWithI r fe d a b)else S.ret false.
Definition unitWithI r fe d wta b:S.CheckCM bool:=match getAppFn wta with
  |EConst T us=>match SourceIndex.find fe T with
    |Some(CIInd cv caps)=>if caps_unitlike caps&&negb(Name_mem T reservedBasisNames)&&
      (length(getAppArgs wta)=?caps_unitParams caps)&&(length us=?length(cv_lparams cv))then
      S.bind(F.typeI r d b)(fun wtb=>match wtb with EForall _ _=>S.ret false|_=>C.defeq r d wta wtb end)
      else S.ret false|_=>S.ret false end|_=>S.ret false end.
Definition unitI r fe d a b:=S.bind(F.typeI r d a)(fun wta=>unitWithI r fe d wta b).
Definition propI r fe d a b:S.CheckCM bool:=
  if CachedPropRead.notProofFast fe a||CachedPropRead.notProofFast fe b then S.ret false else
  if CachedPropRead.isProofFast fe a&&CachedPropRead.isProofFast fe b then S.ret true else
  F.proofIrrelI r d a b.
Definition tailI r fe d a b:=orElseI(unitI r fe d a b)(F.proofIrrelI r d a b).
Definition reverseI r fe d a b:=orElseI(etaI r fe d b a)(tailI r fe d a b).
Definition stuckI r fe d a b:=orElseI(etaI r fe d a b)(reverseI r fe d a b).
Definition lambdaBody mode r d body cod A b:S.CheckCM bool:=
  S.bind(X.inst1 body(EFVar d A)0)(fun b1=>
  S.bind(C.defeq r(S d)b1(EApp b(EFVar d A)))(fun ok=>if ok then
    if verifiedChecks mode then S.bind(C.infer r(S d)b1)(fun t1=>
      S.bind(X.inst1 cod(EFVar d A)0)(fun t2=>C.defeq r(S d)t1 t2))
    else S.ret true else S.ret false)).
Definition lambdaWith mode r d A body b wtb:S.CheckCM bool:=match wtb with
  |EForall A2 cod=>S.bind(C.defeq r d A2 A)(fun ok=>
    if ok then lambdaBody mode r d body cod A b else S.ret false)
  |_=>S.ret false end.
Definition lambdaEta mode r d A body b:S.CheckCM bool:=if CoreCertificates.ioNeutral b then
  S.bind(F.typeI r d b)(lambdaWith mode r d A body b)else S.ret false.

Theorem or_refines first old next tail:S.Refines first old->S.Refines next tail->S.Refines(orElseI first next)(CachedAlternatives.orElseI old tail).
Proof. intros First Next;unfold orElseI,CachedAlternatives.orElseI;apply S.bind_refines;[exact First|intros[];[apply S.ret_refines|exact Next]]. Qed.
Theorem nodes_refine ns:forall T b,S.Refines(projNodesI T b ns)(CachedMajorGuards.projNodesI T b ns).
Proof.
 induction ns;intros;[apply S.ret_refines|].
 cbn[projNodesI CachedMajorGuards.projNodesI];apply S.bind_refines;[apply IHns|intro;apply S.ret_refines].
Qed.
Theorem eta_with_refines r q fe d a b wtb:C.Related r q->
 S.Refines(etaWithI r fe d a b wtb)(CachedStructureBody.etaWithI q fe d a b wtb).
Proof.
 intro Same;unfold etaWithI,CachedStructureBody.etaWithI;destruct(getAppFn a);try apply S.ret_refines.
 destruct(SourceIndex.find fe n)as[ci|];[destruct ci|];try apply S.ret_refines.
 destruct(length(getAppArgs a)=?numParams+numFields);[|apply S.ret_refines].
 destruct(getAppFn wtb);try apply S.ret_refines.
 destruct(SourceIndex.find fe n0)as[ci|];[destruct ci|];try apply S.ret_refines.
 repeat match goal with |- S.Refines(if ?b then _ else _)(if ?b then _ else _)=>destruct b end;try apply S.ret_refines.
 apply S.bind_refines;[apply SourceDiagnosticFire.list_refine|intros[];[|apply S.ret_refines]].
 apply S.bind_refines;[apply I.list_refines;exact Same|intros[];[|apply S.ret_refines]].
 apply S.bind_refines;[apply nodes_refine|intro;apply I.list_refines;exact Same].
Qed.
Theorem eta_refines r q fe d a b:C.Related r q->S.Refines(etaI r fe d a b)(CachedStructureCertificates.etaI q fe d a b).
Proof.
 intro Same;unfold etaI,CachedStructureCertificates.etaI;destruct(CachedGuards.etaCtorShapeC fe a);[|apply S.ret_refines].
 apply S.bind_refines;[apply F.type_refines;exact Same|intro;apply eta_with_refines;exact Same].
Qed.
Theorem unit_with_refines r q fe d wta b:C.Related r q->S.Refines(unitWithI r fe d wta b)(CachedStructureCertificates.unitWithI q fe d wta b).
Proof.
 intro Same;unfold unitWithI,CachedStructureCertificates.unitWithI;destruct(getAppFn wta);try apply S.ret_refines.
 destruct(SourceIndex.find fe n)as[ci|];[destruct ci|];try apply S.ret_refines.
 repeat match goal with |- S.Refines(if ?b then _ else _)(if ?b then _ else _)=>destruct b end;try apply S.ret_refines.
 apply S.bind_refines;[apply F.type_refines;exact Same|intro wtb;destruct wtb;try apply S.ret_refines;apply(C.related_defeq r q Same)].
Qed.
Theorem unit_refines r q fe d a b:C.Related r q->S.Refines(unitI r fe d a b)(CachedStructureCertificates.unitI q fe d a b).
Proof. intro Same;unfold unitI,CachedStructureCertificates.unitI;apply S.bind_refines;[apply F.type_refines;exact Same|intro;apply unit_with_refines;exact Same]. Qed.
Theorem prop_refines r q fe d a b:C.Related r q->S.Refines(propI r fe d a b)(CachedPropositionCertificate.propI q fe d a b).
Proof.
 intro Same;unfold propI,CachedPropositionCertificate.propI.
 repeat match goal with |- S.Refines(if ?b then _ else _)(if ?b then _ else _)=>destruct b end;try apply S.ret_refines;apply F.proof_refines;exact Same.
Qed.
Theorem stuck_refines r q fe d a b:C.Related r q->S.Refines(stuckI r fe d a b)(CachedStuckCertificates.stuckI q fe d a b).
Proof.
 intro Same;unfold stuckI,reverseI,tailI,CachedStuckCertificates.stuckI,CachedStuckCertificates.reverseI,CachedStuckCertificates.tailI.
 apply or_refines;[apply eta_refines;exact Same|].
 apply or_refines;[apply eta_refines;exact Same|].
 apply or_refines;[apply unit_refines;exact Same|apply F.proof_refines;exact Same].
Qed.
Theorem lambda_body_refines mode r q d body cod A b:C.Related r q->S.Refines(lambdaBody mode r d body cod A b)(CachedEtaCertificate.bodyI mode q d body cod A b).
Proof.
 intro Same;unfold lambdaBody,CachedEtaCertificate.bodyI;apply S.bind_refines;[apply X.inst1_refines|intro b1].
 apply S.bind_refines;[apply(C.related_defeq r q Same)|intros[];[|apply S.ret_refines]].
 destruct(verifiedChecks mode);[|apply S.ret_refines].
 apply S.bind_refines;[apply(C.related_infer r q Same)|intro t1].
 apply S.bind_refines;[apply X.inst1_refines|intro;apply(C.related_defeq r q Same)].
Qed.
Theorem lambda_with_refines mode r q d A body b wtb:C.Related r q->S.Refines(lambdaWith mode r d A body b wtb)(CachedEtaCertificate.withI mode q d A body b wtb).
Proof.
 intro Same;destruct wtb;try apply S.ret_refines;cbn[lambdaWith CachedEtaCertificate.withI].
 apply S.bind_refines;[apply(C.related_defeq r q Same)|intros[];[apply lambda_body_refines;exact Same|apply S.ret_refines]].
Qed.
Theorem lambda_refines mode r q d A body b:C.Related r q->S.Refines(lambdaEta mode r d A body b)(CachedEtaCertificate.etaI mode q d A body b).
Proof.
 intro Same;unfold lambdaEta,CachedEtaCertificate.etaI;destruct(CoreCertificates.ioNeutral b);[|apply S.ret_refines].
 apply S.bind_refines;[apply F.type_refines;exact Same|intro;apply lambda_with_refines;exact Same].
Qed.
End SourceDiagnosticStructures.
Print Assumptions SourceDiagnosticStructures.stuck_refines.
Print Assumptions SourceDiagnosticStructures.lambda_refines.
