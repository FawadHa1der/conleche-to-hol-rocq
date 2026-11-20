(** Actual raw-major rescue and normalization order, preserving full
    recursive diagnostics through K, structure eta, and And branches.
    The K branch does not perform the fallback's normalization. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex IotaExecution MajorPreparation CoreLiterals
 CachedGuards CachedMajorGuards CachedMajorBranches CachedMajorConversion CachedMajorPreparation
 SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticRescueCalls.
Import ListNotations BlockInstallation IotaExecution CachedMajorBranches.
Unset Implicit Arguments.
Module SourceDiagnosticMajor.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module F:=SourceDiagnosticRescueCalls.
Definition afterI mode r fe d branch rl cvj cnP T cvT caps major tmaj:S.CheckCM Expr:=
  match getAppFn tmaj with
  |EConst T' ust=>match branch with
    |K=>if Name_eqb T' T&&(length(cv_lparams cvj)=?length ust)then
      if cnP<=?length(getAppArgs tmaj)then
        F.checkedFabricationI mode r d tmaj major
          (mkAppN(EConst(rr_ctor rl)ust)(firstn cnP(getAppArgs tmaj)))else S.ret major
      else S.ret major
    |Eta=>if Name_eqb T' T&&(length(getAppArgs tmaj)=?caps_etaParams caps)&&
      (length ust=?length(cv_lparams cvT))&&capsNeverZero(cv_lparams cvT)ust caps&&
      negb(Name_mem T reservedBasisNames)&&negb(Name_mem(caps_etaCtor caps)reservedBasisNames)&&
      CachedMajorGuards.towerSlotsAllF fe T(caps_etaFields caps)then
      let fab:=mkAppN(EConst(caps_etaCtor caps)ust)(MajorPreparation.etaFabArgs T(getAppArgs tmaj)major(caps_etaFields caps))in
      S.ret(if MajorPreparation.scopeAllowed d fab major then fab else major)
      else S.ret major
    |And=>if Name_eqb T' T&&(length(getAppArgs tmaj)=?cnP)&&
      (length(cv_lparams cvj)=?length ust)&&CachedMajorGuards.andRescueSlotsF fe(rr_ctor rl)cnP ust then
      F.checkedFabricationI mode r d tmaj major
        (mkAppN(EConst(rr_ctor rl)ust)(getAppArgs tmaj++[EProj T 0 major;EProj T 1 major]))
      else S.ret major end
  |_=>S.ret major end.
Definition typedI mode r fe d branch rl cvj cnP T cvT caps major:S.CheckCM Expr:=
  S.bind(F.typeI r d major)(afterI mode r fe d branch rl cvj cnP T cvT caps major).
Definition majorToCtorI mode r fe d(_recName:Name)rules major:S.CheckCM Expr:=
  if CachedGuards.isCtorAppC fe major then S.ret major else match rules with
  |[rl]=>match SourceIndex.find fe(rr_ctor rl)with
    |Some(CICtor cvj cnP _)=>match getAppFn(piResult(cv_type cvj))with
      |EConst T _=>match SourceIndex.find fe T with
        |Some(CIInd cvT caps)=>
          if rr_k rl then typedI mode r fe d K rl cvj cnP T cvT caps major
          else if rr_eta rl then typedI mode r fe d Eta rl cvj cnP T cvT caps major
          else if Name_eqb T MajorPreparation.andName then typedI mode r fe d And rl cvj cnP T cvT caps major
          else S.ret major|_=>S.ret major end
      |_=>S.ret major end|_=>S.ret major end|_=>S.ret major end.
Definition fallbackI mode r fe d recName rules major:S.CheckCM Expr:=
  S.bind(C.whnf r d major)(fun m0=>
  S.bind(F.litMajorToCtorI r fe d m0)(fun m1=>
    majorToCtorI mode r fe d recName rules m1)).
Definition prepareMajorI mode r fe d recName rules major:S.CheckCM Expr:=
  if IotaExecution.recRuleK rules then
    S.bind(majorToCtorI mode r fe d recName rules major)(fun mk=>
      if CachedGuards.isCtorAppC fe mk then F.litMajorToCtorI r fe d mk else S.ret mk)
  else S.bind(if CoreLiterals.isStrLit major then S.ret major
    else majorToCtorI mode r fe d recName rules major)(fun me=>
      if CachedGuards.isCtorAppC fe me then S.ret me else fallbackI mode r fe d recName rules me).

Theorem after_refines mode r q fe d branch rl cvj cnP T cvT caps major tmaj:C.Related r q->
 S.Refines(afterI mode r fe d branch rl cvj cnP T cvT caps major tmaj)(CachedMajorBranches.afterI mode q fe d branch rl cvj cnP T cvT caps major tmaj).
Proof.
 intro Same;unfold afterI,CachedMajorBranches.afterI;destruct(getAppFn tmaj);try apply S.ret_refines.
 destruct branch;repeat match goal with
 | |- S.Refines(if ?b then _ else _)(if ?b then _ else _)=>destruct b end;
 try apply S.ret_refines;apply F.fabrication_refines;exact Same.
Qed.
Theorem typed_refines mode r q fe d branch rl cvj cnP T cvT caps major:C.Related r q->
 S.Refines(typedI mode r fe d branch rl cvj cnP T cvT caps major)(CachedMajorConversion.typedI mode q fe d branch rl cvj cnP T cvT caps major).
Proof.
 intro Same;unfold typedI,CachedMajorConversion.typedI;apply S.bind_refines;
 [apply F.type_refines;exact Same|intro;apply after_refines;exact Same].
Qed.
Theorem major_refines mode r q fe d recName rules major:C.Related r q->
 S.Refines(majorToCtorI mode r fe d recName rules major)(CachedMajorConversion.majorToCtorI mode q fe d recName rules major).
Proof.
 intro Same;unfold majorToCtorI,CachedMajorConversion.majorToCtorI.
 destruct(CachedGuards.isCtorAppC fe major);[apply S.ret_refines|].
 destruct rules as[|rl[|rl' rest]];try apply S.ret_refines.
 destruct(SourceIndex.find fe(rr_ctor rl))as[ci|];[destruct ci|];try apply S.ret_refines.
 destruct(getAppFn(piResult(cv_type val)));try apply S.ret_refines.
 destruct(SourceIndex.find fe n)as[ci|];[destruct ci|];try apply S.ret_refines.
 destruct(rr_k rl);[|destruct(rr_eta rl);[|destruct(Name_eqb n MajorPreparation.andName);[|apply S.ret_refines]]].
 all:apply typed_refines;exact Same.
Qed.
Theorem fallback_refines mode r q fe d recName rules major:C.Related r q->
 S.Refines(fallbackI mode r fe d recName rules major)(CachedMajorPreparation.fallbackI mode q fe d recName rules major).
Proof.
 intro Same;unfold fallbackI,CachedMajorPreparation.fallbackI.
 apply S.bind_refines;[apply(C.related_whnf r q Same)|intro m0].
 apply S.bind_refines;[apply F.literal_refines;exact Same|intro;apply major_refines;exact Same].
Qed.
Theorem prepare_refines mode r q fe d recName rules major:C.Related r q->
 S.Refines(prepareMajorI mode r fe d recName rules major)(CachedMajorPreparation.prepareMajorI mode q fe d recName rules major).
Proof.
 intro Same;unfold prepareMajorI,CachedMajorPreparation.prepareMajorI;destruct(IotaExecution.recRuleK rules).
 - apply S.bind_refines;[apply major_refines;exact Same|intro mk].
   destruct(CachedGuards.isCtorAppC fe mk);[apply F.literal_refines;exact Same|apply S.ret_refines].
 - apply S.bind_refines;[destruct(CoreLiterals.isStrLit major);[apply S.ret_refines|apply major_refines;exact Same]|intro me].
   destruct(CachedGuards.isCtorAppC fe me);[apply S.ret_refines|apply fallback_refines;exact Same].
Qed.
End SourceDiagnosticMajor.
Print Assumptions SourceDiagnosticMajor.prepare_refines.
