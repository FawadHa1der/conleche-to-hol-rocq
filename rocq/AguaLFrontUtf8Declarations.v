(** UTF-8 interpretation extends through every declaration type, body and
    recursor rule. Names, hints, flags, parameters and all metadata are kept. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax AguaLFrontUtf8Syntax.
Import ListNotations AguaLFrontUtf8Syntax.
Unset Implicit Arguments.
Module AguaLFrontUtf8Declarations.
Fixpoint optionMapM{A B}(f:A->option B)(xs:list A):option(list B):=match xs with
|[]=>Some[]|x::rest=>optionBind(f x)(fun y=>option_map(cons y)(optionMapM f rest))end.
Definition decodeConstant(cv:ConstantVal):option ConstantVal:=
 option_map(fun ty=>mkConstantVal(cv_name cv)(cv_lparams cv)ty)(decodeExpr(cv_type cv)).
Definition decodeRule(r:RecRule):option RecRule:=
 option_map(fun rhs=>mkRecRule(rr_ctor r)(rr_nfields r)(rr_ctorParams r)(rr_fire r)rhs(rr_k r)(rr_eta r))(decodeExpr(rr_rhs r)).
Definition decodeInfo(ci:ConstantInfo):option ConstantInfo:=match ci with
|CIAxiom cv=>option_map CIAxiom(decodeConstant cv)
|CIDefn cv value hint=>optionBind(decodeConstant cv)(fun cv'=>option_map(fun value'=>CIDefn cv' value' hint)(decodeExpr value))
|CIThm cv=>option_map CIThm(decodeConstant cv)
|CIInd cv caps=>option_map(fun cv'=>CIInd cv' caps)(decodeConstant cv)
|CICtor cv params fields=>option_map(fun cv'=>CICtor cv' params fields)(decodeConstant cv)
|CIRec cv major prefix rules=>optionBind(decodeConstant cv)(fun cv'=>option_map(fun rules'=>CIRec cv' major prefix rules')(optionMapM decodeRule rules))end.
Definition decodeDeclaration(d:Declaration):option Declaration:=match d with
|DeclAxiom cv=>option_map DeclAxiom(decodeConstant cv)
|DeclDefn cv value hint=>optionBind(decodeConstant cv)(fun cv'=>option_map(fun value'=>DeclDefn cv' value' hint)(decodeExpr value))
|DeclThm cv value=>optionBind(decodeConstant cv)(fun cv'=>option_map(DeclThm cv')(decodeExpr value))
|DeclOpaque cv value=>optionBind(decodeConstant cv)(fun cv'=>option_map(DeclOpaque cv')(decodeExpr value))
|DeclBasis kind=>Some(DeclBasis kind)
|DeclInd block params=>option_map(fun block'=>DeclInd block' params)(optionMapM decodeInfo block)
|DeclQuot kind cv=>option_map(DeclQuot kind)(decodeConstant cv)end.
Theorem decode_constant_metadata before after:decodeConstant before=Some after->
 cv_name after=cv_name before /\cv_lparams after=cv_lparams before /\decodeExpr(cv_type before)=Some(cv_type after).
Proof. unfold decodeConstant;destruct(decodeExpr(cv_type before))eqn:Read;[|discriminate];intro Equal;injection Equal as Same;subst;auto. Qed.
Theorem decode_rule_metadata before after:decodeRule before=Some after->
 rr_ctor after=rr_ctor before /\rr_nfields after=rr_nfields before /\rr_ctorParams after=rr_ctorParams before /\
 rr_fire after=rr_fire before /\rr_k after=rr_k before /\rr_eta after=rr_eta before /\decodeExpr(rr_rhs before)=Some(rr_rhs after).
Proof. unfold decodeRule;destruct(decodeExpr(rr_rhs before))eqn:Read;[|discriminate];intro Equal;injection Equal as Same;subst;repeat split;assumption||reflexivity. Qed.
Example declaration_type_and_value:
 decodeDeclaration(DeclDefn(mkConstantVal(NStr NAnon[195;169])[NStr NAnon[240;159;152;128]]
 (EApp(ESort LZero)(ELit(LitStr[195;169]))))(ELit(LitStr[240;159;152;128]))(HintRegular 7))=
 Some(DeclDefn(mkConstantVal(NStr NAnon[195;169])[NStr NAnon[240;159;152;128]]
 (EApp(ESort LZero)(ELit(LitStr[233]))))(ELit(LitStr[128512]))(HintRegular 7)).
Proof. vm_compute;reflexivity. Qed.
End AguaLFrontUtf8Declarations.
Print Assumptions AguaLFrontUtf8Declarations.decode_rule_metadata.
