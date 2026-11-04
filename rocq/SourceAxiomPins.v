(** Exact StdAxioms.lean shape pins. Recognition uses the stored recursor
    types and does not inspect their rules or assume the axioms' truth. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SyntaxEquality BasisSyntax SourceCanon.
Import ListNotations.
Unset Implicit Arguments.
Module SourceAxiomPins.
Module B:=BasisSyntax.
Definition propextName:=NStr NAnon[112;114;111;112;101;120;116].
Definition choiceName:=NStr(NStr NAnon[67;108;97;115;115;105;99;97;108])[99;104;111;105;99;101].
Definition iffName:=NStr NAnon[73;102;102].
Definition iffIntroName:=NStr iffName[105;110;116;114;111].
Definition iffRecName:=NStr iffName[114;101;99].
Definition nonemptyName:=NStr NAnon[78;111;110;101;109;112;116;121].
Definition nonemptyIntroName:=NStr nonemptyName[105;110;116;114;111].
Definition nonemptyRecName:=NStr nonemptyName[114;101;99].
Definition matchesPin cv pin:=Name_eqb(cv_name cv)(cv_name pin) &&
  list_Name_eqb(cv_lparams cv)(cv_lparams pin) &&SourceCanon.eqTest expr_eq_dec(cv_type cv)(cv_type pin).
Theorem matchesPin_spec : forall cv pin,matchesPin cv pin=true <->cv=pin.
Proof.
  intros[n ps ty][n' ps' ty'];unfold matchesPin;cbn[cv_name cv_lparams cv_type].
  rewrite !andb_true_iff,Name_eqb_eq,list_Name_eqb_eq,SourceCanon.eqTest_true;intuition congruence.
Qed.
Definition iffA:=CIInd(mkConstantVal iffName[](EForall B.prop(EForall B.prop B.prop)))B.defaultCaps.
Definition iffIntroA:=CICtor(mkConstantVal iffIntroName[]
  (EForall B.prop(EForall B.prop(EForall(EForall(EBVar 1)(EBVar 1))
    (EForall(EForall(EBVar 1)(EBVar 3))(B.ap2(EConst iffName[])(EBVar 3)(EBVar 2)))))))2 2.
Definition iffRecIntro:=EForall(EForall(EBVar 2)(EBVar 2))
  (EForall(EForall(EBVar 2)(EBVar 4))
    (EApp(EBVar 2)(B.ap4(EConst iffIntroName[])(EBVar 4)(EBVar 3)(EBVar 1)(EBVar 0)))).
Definition iffRecA:=CIRec(mkConstantVal iffRecName[uParamName]
  (EForall B.prop(EForall B.prop
    (EForall(EForall(B.ap2(EConst iffName[])(EBVar 1)(EBVar 0))(ESort B.u))
      (EForall iffRecIntro(EForall(B.ap2(EConst iffName[])(EBVar 3)(EBVar 2))
        (EApp(EBVar 2)(EBVar 0))))))))4 4[].
Definition propextA:=mkConstantVal propextName[]
  (EForall B.prop(EForall B.prop(EForall(B.ap2(EConst iffName[])(EBVar 1)(EBVar 0))
    (B.ap3(EConst eqName[LSucc LZero])B.prop(EBVar 2)(EBVar 1))))).
Definition nonemptyA:=CIInd(mkConstantVal nonemptyName[uParamName]
  (EForall(ESort B.u)B.prop))B.defaultCaps.
Definition nonemptyIntroA:=CICtor(mkConstantVal nonemptyIntroName[uParamName]
  (EForall(ESort B.u)(EForall(EBVar 0)(EApp(EConst nonemptyName[B.u])(EBVar 1)))))1 1.
Definition nonemptyRecA:=CIRec(mkConstantVal nonemptyRecName[uParamName]
  (EForall(ESort B.u)
    (EForall(EForall(EApp(EConst nonemptyName[B.u])(EBVar 0))B.prop)
      (EForall(EForall(EBVar 1)(EApp(EBVar 1)(B.ap2(EConst nonemptyIntroName[B.u])(EBVar 2)(EBVar 0))))
        (EForall(EApp(EConst nonemptyName[B.u])(EBVar 2))(EApp(EBVar 2)(EBVar 0)))))))3 3[].
Definition choiceA:=mkConstantVal choiceName[uParamName]
  (EForall(ESort B.u)(EForall(EApp(EConst nonemptyName[B.u])(EBVar 0))(EBVar 1))).
Definition eqPresent env:=match Env_find env eqName with Some ci=>ci_eqb ci B.eqRaw|None=>false end.
Definition stdAxiomOk env cv:=if Name_eqb(cv_name cv)propextName then
  eqPresent env &&
  (match Env_find env iffName with Some(CIInd cvI _)=>matchesPin cvI(toConstantVal iffA)|_=>false end) &&
  (match Env_find env iffIntroName with Some(CICtor cvIi 2 2)=>matchesPin cvIi(toConstantVal iffIntroA)|_=>false end) &&
  (match Env_find env iffRecName with Some(CIRec cvIr 4 4 _)=>matchesPin cvIr(toConstantVal iffRecA)|_=>false end) &&
  matchesPin cv propextA
  else if Name_eqb(cv_name cv)choiceName then
  (match Env_find env nonemptyName with Some(CIInd cvN _)=>matchesPin cvN(toConstantVal nonemptyA)|_=>false end) &&
  (match Env_find env nonemptyIntroName with Some(CICtor cvNi 1 1)=>matchesPin cvNi(toConstantVal nonemptyIntroA)|_=>false end) &&
  (match Env_find env nonemptyRecName with Some(CIRec cvNr 3 3 _)=>matchesPin cvNr(toConstantVal nonemptyRecA)|_=>false end) &&
  matchesPin cv choiceA
  else false.
Theorem eq_present : forall env,eqPresent env=true ->Env_find env eqName=Some B.eqRaw.
Proof.
  intros env h;unfold eqPresent in h;destruct(Env_find env eqName)as[ci|]eqn:hf;[|discriminate].
  apply ci_eqb_true in h;subst ci;reflexivity.
Qed.
Theorem accepted_type : forall env cv,stdAxiomOk env cv=true ->cv=propextA \/cv=choiceA.
Proof.
  intros env cv h;unfold stdAxiomOk in h;destruct(Name_eqb(cv_name cv)propextName).
  - apply andb_true_iff in h as[_ hp];left;apply matchesPin_spec;exact hp.
  - destruct(Name_eqb(cv_name cv)choiceName);[|discriminate].
    apply andb_true_iff in h as[_ hp];right;apply matchesPin_spec;exact hp.
Qed.
End SourceAxiomPins.
Print Assumptions SourceAxiomPins.accepted_type.
