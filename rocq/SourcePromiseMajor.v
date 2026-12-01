(** Raw-major preparation follows the source K, eta and And branches.
    Table guards are queried only after all preceding syntactic guards;
    current constructor/former reads precede type-directed fabrication. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex IotaExecution MajorPreparation CoreLiterals
 CachedGuards CachedMajorGuards CachedMajorBranches SourceDiagnosticState SourceDiagnosticMajor SourceDiagnosticRescueCalls
 SourcePromiseState SourcePromiseCore SourcePromiseRescueCalls SourcePromiseQueryProgram SourcePromiseGuardQueries
 SourcePromiseHeadQueries SourcePromiseReductionQueries SourcePromiseBranch.
Import ListNotations BlockInstallation IotaExecution CachedMajorBranches.
Unset Implicit Arguments.
Module SourcePromiseMajor.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module F:=SourcePromiseRescueCalls.
Module Q:=SourcePromiseQueryProgram.
Module G:=SourcePromiseGuardQueries.
Module H:=SourcePromiseHeadQueries.
Module J:=SourcePromiseReductionQueries.
Module B:=SourcePromiseBranch.
Module D:=SourceDiagnosticMajor.
Module DS:=SourceDiagnosticState.
Definition etaGuard T other formerVal caps levels (typeArgs:list Expr):=G.andThen(Q.ret bool(
 Name_eqb other T&&(length typeArgs=?caps_etaParams caps)&&(length levels=?length(cv_lparams formerVal))&&
 capsNeverZero(cv_lparams formerVal)levels caps&&negb(Name_mem T reservedBasisNames)&&negb(Name_mem(caps_etaCtor caps)reservedBasisNames)))
 (J.tower T(caps_etaFields caps)).
Definition andGuard T other rule ctorVal count levels (typeArgs:list Expr):=G.andThen(Q.ret bool(
 Name_eqb other T&&(length typeArgs=?count)&&(length(cv_lparams ctorVal)=?length levels)))
 (J.andSlots(rr_ctor rule)count levels).
Definition afterI mode r d branch rule ctorVal count T formerVal caps major majorType:S.CheckCM Expr:=match getAppFn majorType with
 |EConst other levels=>match branch with
 |K=>if Name_eqb other T&&(length(cv_lparams ctorVal)=?length levels)then
 if count<=?length(getAppArgs majorType)then F.checkedFabricationI mode r d majorType major
 (mkAppN(EConst(rr_ctor rule)levels)(firstn count(getAppArgs majorType)))else S.ret major else S.ret major
 |Eta=>B.choose(etaGuard T other formerVal caps levels(getAppArgs majorType))
 (let fab:=mkAppN(EConst(caps_etaCtor caps)levels)(MajorPreparation.etaFabArgs T(getAppArgs majorType)major(caps_etaFields caps))in
 S.ret(if MajorPreparation.scopeAllowed d fab major then fab else major))(S.ret major)
 |And=>B.choose(andGuard T other rule ctorVal count levels(getAppArgs majorType))
 (F.checkedFabricationI mode r d majorType major(mkAppN(EConst(rr_ctor rule)levels)(getAppArgs majorType++[EProj T 0 major;EProj T 1 major])))(S.ret major)end
 |_=>S.ret major end.
Definition typedI mode r d branch rule ctorVal count T formerVal caps major:=S.bind(F.typeI r d major)(afterI mode r d branch rule ctorVal count T formerVal caps major).
Definition former mode r d rule ctorVal count T major found:S.CheckCM Expr:=match found with
 |Some(CIInd formerVal caps)=>if rr_k rule then typedI mode r d K rule ctorVal count T formerVal caps major
 else if rr_eta rule then typedI mode r d Eta rule ctorVal count T formerVal caps major
 else if Name_eqb T MajorPreparation.andName then typedI mode r d And rule ctorVal count T formerVal caps major else S.ret major
 |_=>S.ret major end.
Definition constructor mode r d rule major found:S.CheckCM Expr:=match found with
 |Some(CICtor ctorVal count _)=>match getAppFn(piResult(cv_type ctorVal))with
 |EConst T _=>S.bind(S.constant T)(former mode r d rule ctorVal count T major)|_=>S.ret major end
 |_=>S.ret major end.
Definition majorToCtorI mode r d(recName:Name)rules major:=B.choose(H.constructor major)(S.ret major)
 (match rules with[rule]=>S.bind(S.constant(rr_ctor rule))(constructor mode r d rule major)|_=>S.ret major end).
Definition fallbackI mode r d recName rules major:=S.bind(C.whnf r d major)(fun first=>
 S.bind(F.litMajorToCtorI r d first)(fun second=>majorToCtorI mode r d recName rules second)).
Definition prepareMajorI mode r d recName rules major:=if IotaExecution.recRuleK rules then
 S.bind(majorToCtorI mode r d recName rules major)(fun next=>B.choose(H.constructor next)(F.litMajorToCtorI r d next)(S.ret next))else
 S.bind(if CoreLiterals.isStrLit major then S.ret major else majorToCtorI mode r d recName rules major)(fun next=>
 B.choose(H.constructor next)(S.ret next)(fallbackI mode r d recName rules next)).
Definition sourceFormer mode r fe d rule ctorVal count T major found:DS.CheckCM Expr:=match found with
 |Some(CIInd formerVal caps)=>if rr_k rule then D.typedI mode r fe d K rule ctorVal count T formerVal caps major
 else if rr_eta rule then D.typedI mode r fe d Eta rule ctorVal count T formerVal caps major
 else if Name_eqb T MajorPreparation.andName then D.typedI mode r fe d And rule ctorVal count T formerVal caps major else DS.ret major
 |_=>DS.ret major end.
Definition sourceConstructor mode r fe d rule major found:DS.CheckCM Expr:=match found with
 |Some(CICtor ctorVal count _)=>match getAppFn(piResult(cv_type ctorVal))with
 |EConst T _=>sourceFormer mode r fe d rule ctorVal count T major(SourceIndex.find fe T)|_=>DS.ret major end
 |_=>DS.ret major end.
Theorem after_same fe mode r q d branch rule ctorVal count T formerVal caps major majorType:C.Related fe r q->
 S.Same fe(afterI mode r d branch rule ctorVal count T formerVal caps major majorType)
 (D.afterI mode q fe d branch rule ctorVal count T formerVal caps major majorType).
Proof.
 intro Same;unfold afterI,D.afterI;destruct(getAppFn majorType);try apply S.ret_same.
 destruct branch.
 - destruct(Name_eqb n T&&(length(cv_lparams ctorVal)=?length l));[|apply S.ret_same].
   destruct(count<=?length(getAppArgs majorType));[apply F.fabrication_refines;exact Same|apply S.ret_same].
 - apply B.source;[unfold etaGuard;rewrite G.and_exact,J.tower_exact;reflexivity|apply S.ret_same|apply S.ret_same].
 - apply B.source;[unfold andGuard;rewrite G.and_exact,J.and_exact;reflexivity|apply F.fabrication_refines;exact Same|apply S.ret_same].
Qed.
Theorem typed_same fe mode r q d branch rule ctorVal count T formerVal caps major:C.Related fe r q->
 S.Same fe(typedI mode r d branch rule ctorVal count T formerVal caps major)(D.typedI mode q fe d branch rule ctorVal count T formerVal caps major).
Proof. intro Same;unfold typedI,D.typedI;apply S.bind_same;[apply F.type_refines;exact Same|intro;apply after_same;exact Same]. Qed.
Theorem former_same fe mode r q d rule ctorVal count T major found:C.Related fe r q->
 S.Same fe(former mode r d rule ctorVal count T major found)(sourceFormer mode q fe d rule ctorVal count T major found).
Proof.
 intro Same;unfold former,sourceFormer;destruct found as[ci|];[destruct ci|];try apply S.ret_same.
 destruct(rr_k rule);[apply typed_same;exact Same|];destruct(rr_eta rule);[apply typed_same;exact Same|].
 destruct(Name_eqb T MajorPreparation.andName);[apply typed_same;exact Same|apply S.ret_same].
Qed.
Theorem constructor_same fe mode r q d rule major found:C.Related fe r q->
 S.Same fe(constructor mode r d rule major found)(sourceConstructor mode q fe d rule major found).
Proof.
 intro Same;unfold constructor,sourceConstructor;destruct found as[ci|];[destruct ci|];try apply S.ret_same.
 destruct(getAppFn(piResult(cv_type val)));try apply S.ret_same.
 change(S.Same fe(S.bind(S.constant n)(former mode r d rule val numParams n major))
 (DS.bind(DS.ret(SourceIndex.find fe n))(sourceFormer mode q fe d rule val numParams n major))).
 apply S.bind_same;[apply S.constant_same|intro;apply former_same;exact Same].
Qed.
Theorem major_same fe mode r q d recName rules major:C.Related fe r q->
 S.Same fe(majorToCtorI mode r d recName rules major)(D.majorToCtorI mode q fe d recName rules major).
Proof.
 intro Same;unfold majorToCtorI,D.majorToCtorI;apply B.source;[apply H.constructor_exact|apply S.ret_same|].
 destruct rules as[|rule[|next rest]];try apply S.ret_same.
 change(S.Same fe(S.bind(S.constant(rr_ctor rule))(constructor mode r d rule major))
 (DS.bind(DS.ret(SourceIndex.find fe(rr_ctor rule)))(sourceConstructor mode q fe d rule major))).
 apply S.bind_same;[apply S.constant_same|intro;apply constructor_same;exact Same].
Qed.
Theorem fallback_same fe mode r q d recName rules major:C.Related fe r q->
 S.Same fe(fallbackI mode r d recName rules major)(D.fallbackI mode q fe d recName rules major).
Proof.
 intro Same;unfold fallbackI,D.fallbackI;apply S.bind_same;[apply(C.related_whnf fe r q Same)|intro first].
 apply S.bind_same;[apply F.literal_refines;exact Same|intro;apply major_same;exact Same].
Qed.
Theorem prepare_same fe mode r q d recName rules major:C.Related fe r q->
 S.Same fe(prepareMajorI mode r d recName rules major)(D.prepareMajorI mode q fe d recName rules major).
Proof.
 intro Same;unfold prepareMajorI,D.prepareMajorI;destruct(IotaExecution.recRuleK rules).
 - apply S.bind_same;[apply major_same;exact Same|intro next].
   apply B.source;[apply H.constructor_exact|apply F.literal_refines;exact Same|apply S.ret_same].
 - apply S.bind_same;[destruct(CoreLiterals.isStrLit major);[apply S.ret_same|apply major_same;exact Same]|intro next].
   apply B.source;[apply H.constructor_exact|apply S.ret_same|apply fallback_same;exact Same].
Qed.
End SourcePromiseMajor.
Print Assumptions SourcePromiseMajor.prepare_same.
