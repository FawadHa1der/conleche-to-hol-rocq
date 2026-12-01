(** Structure equality preserves the exact constructor/former and
    proposition-reader queries, including both guarded eta alternatives. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreCertificates MajorPreparation
 CachedMajorGuards CachedGuards CachedPropRead SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticFire SourceDiagnosticIotaChecks SourceDiagnosticRescueCalls SourceDiagnosticStructures
 SourcePromiseState SourcePromiseCore SourcePromiseSyntax SourcePromiseIotaChecks
 SourcePromiseFire SourcePromiseRescueCalls SourcePromiseQueryProgram SourcePromiseGuardQueries
 SourcePromiseHeadQueries SourcePromiseReductionQueries SourcePromisePropRead SourcePromiseBranch.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourcePromiseStructures.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module X:=SourcePromiseSyntax.
Module I:=SourcePromiseIotaChecks.
Module F:=SourcePromiseRescueCalls.
Module Q:=SourcePromiseQueryProgram.
Module G:=SourcePromiseGuardQueries.
Module H:=SourcePromiseHeadQueries.
Module J:=SourcePromiseReductionQueries.
Module P:=SourcePromisePropRead.
Module B:=SourcePromiseBranch.
Module D:=SourceDiagnosticStructures.
Module DS:=SourceDiagnosticState.
Definition orElseI(first next:S.CheckCM bool):S.CheckCM bool:=S.bind first(fun ok=>if ok then S.ret true else next).
Fixpoint projNodesI T b ns:S.CheckCM(list Expr):=match ns with
 |[]=>S.ret[]|i::rest=>S.bind(projNodesI T b rest)(fun rs=>S.ret(EProj T i b::rs))end.
Definition etaGuard c cvc T cvT caps (us':list Level)(typeArgs:list Expr):=G.andThen(Q.ret bool(
 caps_eta caps&&Name_eqb(caps_etaCtor caps)c&&negb(Name_mem T reservedBasisNames)&&negb(Name_mem c reservedBasisNames)&&
 (length typeArgs=?caps_etaParams caps)&&(length us'=?length(cv_lparams cvT))&&
 CoreCertificates.namesEq(cv_lparams cvc)(cv_lparams cvT)))(J.tower T(caps_etaFields caps)).
Definition etaTail r d a b T caps us us' wtb:=
 S.bind(SourcePromiseFire.levelListI us us')(fun ul=>if ul then
 S.bind(I.defEqListI r d(firstn(caps_etaParams caps)(getAppArgs a))(getAppArgs wtb))(fun ps=>if ps then
 S.bind(projNodesI T b(seq 0(caps_etaFields caps)))(fun projs=>I.defEqListI r d(skipn(caps_etaParams caps)(getAppArgs a))projs)
 else S.ret false)else S.ret false).
Definition etaFormer r d a b wtb c us cvc T us' found:S.CheckCM bool:=match found with
 |Some(CIInd cvT caps)=>B.choose(etaGuard c cvc T cvT caps us'(getAppArgs wtb))
 (etaTail r d a b T caps us us' wtb)(S.ret false)|_=>S.ret false end.
Definition etaCtor r d a b wtb c us found:S.CheckCM bool:=match found with
 |Some(CICtor cvc cnP cnF)=>if length(getAppArgs a)=?cnP+cnF then match getAppFn wtb with
 |EConst T us'=>S.bind(S.constant T)(etaFormer r d a b wtb c us cvc T us')|_=>S.ret false end
 else S.ret false|_=>S.ret false end.
Definition etaWithI r d a b wtb:S.CheckCM bool:=match getAppFn a with
 |EConst c us=>S.bind(S.constant c)(etaCtor r d a b wtb c us)|_=>S.ret false end.
Definition etaI r d a b:=B.choose(H.eta a)(S.bind(F.typeI r d b)(etaWithI r d a b))(S.ret false).
Definition unitFormer r d wta b T (us:list Level) found:S.CheckCM bool:=match found with
 |Some(CIInd cv caps)=>if caps_unitlike caps&&negb(Name_mem T reservedBasisNames)&&
 (length(getAppArgs wta)=?caps_unitParams caps)&&(length us=?length(cv_lparams cv))then
 S.bind(F.typeI r d b)(fun wtb=>match wtb with EForall _ _=>S.ret false|_=>C.defeq r d wta wtb end)
 else S.ret false|_=>S.ret false end.
Definition unitWithI r d wta b:=match getAppFn wta with
 |EConst T us=>S.bind(S.constant T)(unitFormer r d wta b T us)|_=>S.ret false end.
Definition unitI r d a b:=S.bind(F.typeI r d a)(fun wta=>unitWithI r d wta b).
Definition orQuery first second:=Q.bind bool bool first(fun value=>if value then Q.ret bool true else second).
Definition propI r d a b:=B.choose(orQuery(P.notProof a)(P.notProof b))(S.ret false)
 (B.choose(G.andThen(P.isProof a)(P.isProof b))(S.ret true)(F.proofIrrelI r d a b)).
Definition tailI r d a b:=orElseI(unitI r d a b)(F.proofIrrelI r d a b).
Definition reverseI r d a b:=orElseI(etaI r d b a)(tailI r d a b).
Definition stuckI r d a b:=orElseI(etaI r d a b)(reverseI r d a b).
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

Definition sourceEtaTail r d a b T caps us us' wtb:=
 DS.bind(SourceDiagnosticFire.levelListI us us')(fun ul=>if ul then
 DS.bind(SourceDiagnosticIotaChecks.defEqListI r d(firstn(caps_etaParams caps)(getAppArgs a))(getAppArgs wtb))(fun ps=>if ps then
 DS.bind(D.projNodesI T b(seq 0(caps_etaFields caps)))(fun projs=>SourceDiagnosticIotaChecks.defEqListI r d(skipn(caps_etaParams caps)(getAppArgs a))projs)
 else DS.ret false)else DS.ret false).
Definition sourceEtaFormer r fe d a b wtb c us cvc T us' found:DS.CheckCM bool:=match found with
 |Some(CIInd cvT caps)=>if caps_eta caps&&Name_eqb(caps_etaCtor caps)c&&
 negb(Name_mem T reservedBasisNames)&&negb(Name_mem c reservedBasisNames)&&
 (length(getAppArgs wtb)=?caps_etaParams caps)&&(length us'=?length(cv_lparams cvT))&&
 CoreCertificates.namesEq(cv_lparams cvc)(cv_lparams cvT)&&CachedMajorGuards.towerSlotsAllF fe T(caps_etaFields caps)
 then sourceEtaTail r d a b T caps us us' wtb else DS.ret false|_=>DS.ret false end.
Definition sourceEtaCtor r fe d a b wtb c us found:DS.CheckCM bool:=match found with
 |Some(CICtor cvc cnP cnF)=>if length(getAppArgs a)=?cnP+cnF then match getAppFn wtb with
 |EConst T us'=>sourceEtaFormer r fe d a b wtb c us cvc T us'(SourceIndex.find fe T)|_=>DS.ret false end
 else DS.ret false|_=>DS.ret false end.
Definition sourceUnitFormer r d wta b T (us:list Level) found:DS.CheckCM bool:=match found with
 |Some(CIInd cv caps)=>if caps_unitlike caps&&negb(Name_mem T reservedBasisNames)&&
 (length(getAppArgs wta)=?caps_unitParams caps)&&(length us=?length(cv_lparams cv))then
 DS.bind(SourceDiagnosticRescueCalls.typeI r d b)(fun wtb=>match wtb with EForall _ _=>DS.ret false|_=>SourceDiagnosticCore.defeq r d wta wtb end)
 else DS.ret false|_=>DS.ret false end.
Theorem or_refines fe first old next tail:S.Same fe first old->S.Same fe next tail->S.Same fe(orElseI first next)(D.orElseI old tail).
Proof. intros First Next;unfold orElseI,D.orElseI;apply S.bind_same;[exact First|intros[];[apply S.ret_same|exact Next]]. Qed.
Theorem nodes_refine fe ns:forall T b,S.Same fe(projNodesI T b ns)(D.projNodesI T b ns).
Proof. induction ns;intros;[apply S.ret_same|];cbn[projNodesI D.projNodesI];apply S.bind_same;[apply IHns|intro;apply S.ret_same]. Qed.
Theorem eta_tail_same fe r q d a b T caps us us' wtb:C.Related fe r q->
 S.Same fe(etaTail r d a b T caps us us' wtb)(sourceEtaTail q d a b T caps us us' wtb).
Proof.
 intro Same;unfold etaTail,sourceEtaTail;apply S.bind_same;[apply SourcePromiseFire.list_same|intros[];[|apply S.ret_same]].
 apply S.bind_same;[apply I.list_refines;exact Same|intros[];[|apply S.ret_same]].
 apply S.bind_same;[apply nodes_refine|intro;apply I.list_refines;exact Same].
Qed.
Theorem eta_former_same fe r q d a b wtb c us cvc T us' found:C.Related fe r q->
 S.Same fe(etaFormer r d a b wtb c us cvc T us' found)(sourceEtaFormer q fe d a b wtb c us cvc T us' found).
Proof.
 intro Same;unfold etaFormer,sourceEtaFormer;destruct found as[ci|];[destruct ci|];try apply S.ret_same.
 apply B.source;[unfold etaGuard;rewrite G.and_exact,J.tower_exact;reflexivity|apply eta_tail_same;exact Same|apply S.ret_same].
Qed.
Theorem eta_ctor_same fe r q d a b wtb c us found:C.Related fe r q->
 S.Same fe(etaCtor r d a b wtb c us found)(sourceEtaCtor q fe d a b wtb c us found).
Proof.
 intro Same;unfold etaCtor,sourceEtaCtor;destruct found as[ci|];[destruct ci|];try apply S.ret_same.
 destruct(length(getAppArgs a)=?numParams+numFields);[|apply S.ret_same].
 destruct(getAppFn wtb);try apply S.ret_same.
 change(S.Same fe(S.bind(S.constant n)(etaFormer r d a b wtb c us val n l))
 (DS.bind(DS.ret(SourceIndex.find fe n))(sourceEtaFormer q fe d a b wtb c us val n l))).
 apply S.bind_same;[apply S.constant_same|intro;apply eta_former_same;exact Same].
Qed.
Theorem eta_with_refines fe r q d a b wtb:C.Related fe r q->S.Same fe(etaWithI r d a b wtb)(D.etaWithI q fe d a b wtb).
Proof.
 intro Same;unfold etaWithI,D.etaWithI;destruct(getAppFn a);try apply S.ret_same.
 change(S.Same fe(S.bind(S.constant n)(etaCtor r d a b wtb n l))
 (DS.bind(DS.ret(SourceIndex.find fe n))(sourceEtaCtor q fe d a b wtb n l))).
 apply S.bind_same;[apply S.constant_same|intro;apply eta_ctor_same;exact Same].
Qed.
Theorem eta_refines fe r q d a b:C.Related fe r q->S.Same fe(etaI r d a b)(D.etaI q fe d a b).
Proof.
 intro Same;unfold etaI,D.etaI;apply B.source;[apply H.eta_exact| |apply S.ret_same].
 apply S.bind_same;[apply F.type_refines;exact Same|intro;apply eta_with_refines;exact Same].
Qed.
Theorem unit_former_same fe r q d wta b T us found:C.Related fe r q->
 S.Same fe(unitFormer r d wta b T us found)(sourceUnitFormer q d wta b T us found).
Proof.
 intro Same;unfold unitFormer,sourceUnitFormer;destruct found as[ci|];[destruct ci|];try apply S.ret_same.
 repeat match goal with |-S.Same _ (if ?test then _ else _)(if ?test then _ else _)=>destruct test end;try apply S.ret_same.
 apply S.bind_same;[apply F.type_refines;exact Same|intro wtb;destruct wtb;try apply S.ret_same;apply(C.related_defeq fe r q Same)].
Qed.
Theorem unit_with_refines fe r q d wta b:C.Related fe r q->S.Same fe(unitWithI r d wta b)(D.unitWithI q fe d wta b).
Proof.
 intro Same;unfold unitWithI,D.unitWithI;destruct(getAppFn wta);try apply S.ret_same.
 change(S.Same fe(S.bind(S.constant n)(unitFormer r d wta b n l))
 (DS.bind(DS.ret(SourceIndex.find fe n))(sourceUnitFormer q d wta b n l))).
 apply S.bind_same;[apply S.constant_same|intro;apply unit_former_same;exact Same].
Qed.
Theorem unit_refines fe r q d a b:C.Related fe r q->S.Same fe(unitI r d a b)(D.unitI q fe d a b).
Proof. intro Same;unfold unitI,D.unitI;apply S.bind_same;[apply F.type_refines;exact Same|intro;apply unit_with_refines;exact Same]. Qed.
Theorem or_query_exact constants tables first second:Q.interpret bool(orQuery first second)constants tables=
 Q.interpret bool first constants tables||Q.interpret bool second constants tables.
Proof. unfold orQuery;rewrite Q.bind_interpret;destruct(Q.interpret bool first constants tables);reflexivity. Qed.
Theorem prop_refines fe r q d a b:C.Related fe r q->S.Same fe(propI r d a b)(D.propI q fe d a b).
Proof.
 intro Same;unfold propI,D.propI;apply B.source;[rewrite or_query_exact,!P.not_exact;reflexivity|apply S.ret_same|].
 apply B.source;[rewrite G.and_exact,!P.is_exact;reflexivity|apply S.ret_same|apply F.proof_refines;exact Same].
Qed.
Theorem stuck_refines fe r q d a b:C.Related fe r q->S.Same fe(stuckI r d a b)(D.stuckI q fe d a b).
Proof.
 intro Same;unfold stuckI,reverseI,tailI,D.stuckI,D.reverseI,D.tailI.
 apply or_refines;[apply eta_refines;exact Same|].
 apply or_refines;[apply eta_refines;exact Same|].
 apply or_refines;[apply unit_refines;exact Same|apply F.proof_refines;exact Same].
Qed.
Theorem lambda_body_refines fe mode r q d body cod A b:C.Related fe r q->S.Same fe(lambdaBody mode r d body cod A b)(D.lambdaBody mode q d body cod A b).
Proof.
 intro Same;unfold lambdaBody,D.lambdaBody;apply S.bind_same;[apply X.inst1_same|intro b1].
 apply S.bind_same;[apply(C.related_defeq fe r q Same)|intros[];[|apply S.ret_same]].
 destruct(verifiedChecks mode);[|apply S.ret_same].
 apply S.bind_same;[apply(C.related_infer fe r q Same)|intro t1].
 apply S.bind_same;[apply X.inst1_same|intro;apply(C.related_defeq fe r q Same)].
Qed.
Theorem lambda_with_refines fe mode r q d A body b wtb:C.Related fe r q->S.Same fe(lambdaWith mode r d A body b wtb)(D.lambdaWith mode q d A body b wtb).
Proof.
 intro Same;destruct wtb;try apply S.ret_same;cbn[lambdaWith D.lambdaWith].
 apply S.bind_same;[apply(C.related_defeq fe r q Same)|intros[];[apply lambda_body_refines;exact Same|apply S.ret_same]].
Qed.
Theorem lambda_refines fe mode r q d A body b:C.Related fe r q->S.Same fe(lambdaEta mode r d A body b)(D.lambdaEta mode q d A body b).
Proof.
 intro Same;unfold lambdaEta,D.lambdaEta;destruct(CoreCertificates.ioNeutral b);[|apply S.ret_same].
 apply S.bind_same;[apply F.type_refines;exact Same|intro;apply lambda_with_refines;exact Same].
Qed.
End SourcePromiseStructures.
Print Assumptions SourcePromiseStructures.stuck_refines.
Print Assumptions SourcePromiseStructures.prop_refines.
Print Assumptions SourcePromiseStructures.lambda_refines.
