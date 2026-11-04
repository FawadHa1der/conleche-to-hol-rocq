(** Compiler-trust pins and the actual opaque identity certificate gate,
    from TrustAxioms.lean, TrustPins.lean and Checker.lean. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SyntaxEquality BasisSyntax BlockInstall CoreNative SourceValues SourceAxiomPins.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTrustStage.
Import BlockInstallation SourceAxiomPins CoreNative.
Module B:=BasisSyntax.
Definition trueName:=NStr NAnon[84;114;117;101].
Definition trueIntroName:=NStr trueName[105;110;116;114;111].
Definition leanName:=NStr NAnon[76;101;97;110].
Definition trustCompilerName:=NStr leanName[116;114;117;115;116;67;111;109;112;105;108;101;114].
Definition reduceNatName:=NStr leanName[114;101;100;117;99;101;78;97;116].
Definition reduceBoolName:=NStr leanName[114;101;100;117;99;101;66;111;111;108].
Definition ofReduceNatName:=NStr leanName[111;102;82;101;100;117;99;101;78;97;116].
Definition ofReduceBoolName:=NStr leanName[111;102;82;101;100;117;99;101;66;111;111;108].
Definition reduceOpNames:=[reduceNatName;reduceBoolName].
Definition ofReduceOp n:=if Name_eqb n ofReduceNatName then reduceNatName else reduceBoolName.
Definition trueCvA:=mkConstantVal trueName[](ESort LZero).
Definition trueIntroCvA:=mkConstantVal trueIntroName[](EConst trueName[]).
Definition trustCompilerA:=mkConstantVal trustCompilerName[](EConst trueName[]).
Definition boolCvA:=mkConstantVal boolName[](ESort(LSucc LZero)).
Definition reduceElemName c:=if Name_eqb c reduceNatName then natName else boolName.
Definition reduceElemTy c:=if Name_eqb c reduceNatName then EConst natName[]else EConst boolName[].
Definition reduceOpRaw c:=mkConstantVal c[](EForall(reduceElemTy c)(reduceElemTy c)).
Definition ofReduceRaw n:=
  let c:=ofReduceOp n in let ty:=reduceElemTy c in
  let eqApp x y:=B.ap3(EConst eqName[LSucc LZero])ty x y in
  mkConstantVal n[](EForall ty(EForall ty
    (EForall(eqApp(EApp(EConst c[])(EBVar 1))(EBVar 0))(eqApp(EBVar 2)(EBVar 1))))).
Definition reduceNatCvA:=reduceOpRaw reduceNatName.
Definition reduceBoolCvA:=reduceOpRaw reduceBoolName.
Definition ofReduceNatA:=ofReduceRaw ofReduceNatName.
Definition ofReduceBoolA:=ofReduceRaw ofReduceBoolName.
Definition reduceOpCvA c:=if Name_eqb c reduceNatName then reduceNatCvA else reduceBoolCvA.
Definition ofReducePinA n:=if Name_eqb n ofReduceNatName then ofReduceNatA else ofReduceBoolA.
Definition trustCompilerOk env cv:=
  (match Env_find env trueName with Some(CIInd cvT _)=>matchesPin cvT trueCvA|_=>false end) &&
  (match Env_find env trueIntroName with Some(CICtor cvTi 0 0)=>matchesPin cvTi trueIntroCvA|_=>false end) &&
  matchesPin cv trustCompilerA.
Definition reduceStoredOk env c:=match Env_find env c with
  | Some(CIAxiom cvR)=>matchesPin cvR(reduceOpCvA c)|_=>false end.
Definition reduceElemOk env c:=if Name_eqb c reduceNatName then
  match Env_find env natName with Some ci=>ci_eqb ci B.natRaw|None=>false end
  else match Env_find env boolName with Some(CIInd cvB _)=>matchesPin cvB boolCvA|_=>false end.
Definition ofReduceAxOk env cv:=let c:=ofReduceOp(cv_name cv)in
  eqPresent env &&reduceElemOk env c &&reduceStoredOk env c &&matchesPin cv(ofReducePinA(cv_name cv)).
Definition reduceNatDeclPin:=ELam(EConst natName[])(EBVar 0).
Definition reduceBoolDeclPin:=ELam(EConst boolName[])(EBVar 0).
Definition reduceDeclPin c:=if Name_eqb c reduceNatName then reduceNatDeclPin else reduceBoolDeclPin.
Definition reducePinGuard env c:=looseBVarsBounded 0(reduceDeclPin c) &&negb(hasFvar(reduceDeclPin c)) &&
  allLevelParamsDefined[](reduceDeclPin c) &&constsResolve env(reduceDeclPin c).
Definition reduceCertVar c:=EFVar 0(reduceElemTy c).
Definition checkReducePin ops env env2 c value : Result unit:=
  guard(reduceStoredOk env2 c &&reduceElemOk env c)Unsupported CoreReductionUnsupported;;
  guard(reducePinGuard env c)Unsupported UnresolvedConstant;;
  okPin<-opDefEq ops env 0 value(reduceDeclPin c);;
  guard okPin Unsupported CoreReductionUnsupported;;
  ok<-opDefEq ops env 1(EApp value(reduceCertVar c))(reduceCertVar c);;
  guard ok Internal CoreReductionUnsupported.
Definition opaque ops env cv value : Result Env:=
  checkConstantVal ops env cv;;env2<-SourceValues.checkOpaqueVal ops env cv value;;
  (if Name_mem(cv_name cv)reduceOpNames then checkReducePin ops env env2(cv_name cv)value else ret tt);;
  ret env2.
Theorem certificate : forall ops env env2 c value,checkReducePin ops env env2 c value=ret tt ->
  reduceStoredOk env2 c=true /\reduceElemOk env c=true /\reducePinGuard env c=true /\
  opDefEq ops env 0 value(reduceDeclPin c)=ret true /\
  opDefEq ops env 1(EApp value(reduceCertVar c))(reduceCertVar c)=ret true.
Proof.
  intros ops env env2 c value h;unfold checkReducePin in h.
  apply bind_ok in h as[[][hg h]];apply bind_ok in h as[[][hp h]].
  apply bind_ok in h as[b[he h]];apply bind_ok in h as[[][hb h]].
  apply bind_ok in h as[b'[he' hb']].
  apply guard_ok in hg as[hg _];apply andb_true_iff in hg as[hs hx].
  apply guard_ok in hp as[hp _];apply guard_ok in hb as[hb _];apply guard_ok in hb' as[hb' _].
  subst b b';repeat split;assumption.
Qed.
Theorem opaque_run : forall ops env cv value env',opaque ops env cv value=ret env' ->
  checkConstantVal ops env cv=ret tt /\SourceValues.checkOpaqueVal ops env cv value=ret env' /\
  (Name_mem(cv_name cv)reduceOpNames=true ->checkReducePin ops env env'(cv_name cv)value=ret tt).
Proof.
  intros ops env cv value env' h;unfold opaque in h.
  apply bind_ok in h as[[][hc h]];apply bind_ok in h as[env2[hv h]];apply bind_ok in h as[[][hp h]].
  inversion h;subst env2;split;[exact hc|split;[exact hv|intro hr;rewrite hr in hp;exact hp]].
Qed.
End SourceTrustStage.
Print Assumptions SourceTrustStage.certificate.
