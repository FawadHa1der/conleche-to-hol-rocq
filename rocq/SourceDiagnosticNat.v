(** Source diagnostic structural-Nat certification and immediate native
    definition installation. The recursive operations use the old index;
    stored-shape checks use the unpushed overlay, and installation is last. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import Syntax BlockInstall CoreNative SourceIndex SourceCheckerSplit
 NatOperationChecks CachedNatPins CachedNatEquations CachedNatDefinitionStage
 DisplayName ScanTypes SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticCore
 SourceDiagnosticValues SourceDiagnosticDeclarationValues SourceDiagnosticWf.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourceDiagnosticNat.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module N:=NatOperationChecks.
Definition named prefix c suffix:=ScanTypes.bytes prefix++DisplayName.render c++ScanTypes.bytes suffix.
Fixpoint certify r equations:S.CheckCM bool:=match equations with
 |[]=>S.ret true|(a,b)::rest=>S.bind(C.defeq r 2 a b)(fun ok=>if ok then certify r rest else S.ret false)end.
Definition structural r (fe:SourceIndex.Indexed) after c:S.CheckCM unit:=
 if Name_mem c CoreNative.natOpNames then
 S.bind(S.lift(R.guard(CachedNatPins.guard after c&&forallb(CachedNatPins.stored after)(N.natOpDeps c))Unsupported NativeNatUnsupported
 (named("nonstandard structural Nat operation environment ("%string)c(")"%string))))(fun _=>
 match SourceIndex.find after c with
 |Some(CIDefn _ value _)=>S.bind(certify r(map(fun ab=>(N.substConst0 c value(fst ab),N.substConst0 c value(snd ab)))(N.natOpEquations 0 c)))
  (fun ok=>S.lift(R.guard ok Unsupported NativeNatUnsupported
   (named("nonstandard structural Nat operation ("%string)c(")"%string))))
 |_=>S.lift(R.fail Internal NativeNatUnsupported(named("structural Nat operation not stored ("%string)c(")"%string)))end)
 else S.ret tt.
Definition check r pins fe cv value hint:=
 S.bind(SourceDiagnosticDeclarationValues.constant r fe cv)(fun _=>
 S.bind(S.lift(R.guard(Name_mem(cv_name cv)CoreNative.natOpNames||Name_mem(cv_name cv)CoreNative.natDivModNames)Internal NativeNatUnsupported
 (named("definition "%string)(cv_name cv)(" reached the ordinary step"%string))))(fun _=>
 S.bind(SourceDiagnosticDeclarationValues.value r SourceCheckerSplit.DefinitionValue fe cv value)(fun _=>
 let ci:=CIDefn cv value hint in let after:=SourceIndex.overlay fe[ci]in
 S.bind(structural r fe after(cv_name cv))(fun _=>
 S.bind(if Name_mem(cv_name cv)CoreNative.natDivModNames then SourceDiagnosticWf.check r pins fe after(cv_name cv)else S.ret tt)(fun _=>
 S.ret(SourceIndex.push fe ci)))))).
Theorem certify_refines r q equations:C.Related r q->S.Refines(certify r equations)(CachedNatEquations.certify q equations).
Proof.
 intro Same;induction equations as[|[a b]rest IH];[apply S.ret_refines|].
 cbn[certify CachedNatEquations.certify];apply S.bind_refines;[apply(C.related_defeq r q Same)|intros[];[exact IH|apply S.ret_refines]].
Qed.
Theorem structural_refines r q fe after c:C.Related r q->S.Refines(structural r fe after c)(CachedNatEquations.structural q fe after c).
Proof.
 intro Same;unfold structural,CachedNatEquations.structural;destruct(Name_mem c CoreNative.natOpNames);[|apply S.ret_refines].
 apply S.bind_refines;[apply SourceDiagnosticValues.lift_same;apply R.erase_guard|intro].
 destruct(SourceIndex.find after c)as[ci|];[destruct ci|];try(intro s;reflexivity).
 apply S.bind_refines;[apply certify_refines;exact Same|intro;apply SourceDiagnosticValues.lift_same;apply R.erase_guard].
Qed.
Theorem check_refines r q pins fe cv value hint:C.Related r q->S.Refines(check r pins fe cv value hint)(CachedNatDefinitionStage.check q pins fe cv value hint).
Proof.
 intro Same;unfold check,CachedNatDefinitionStage.check.
 apply S.bind_refines;[apply SourceDiagnosticDeclarationValues.constant_refines;exact Same|intro].
 apply S.bind_refines;[apply SourceDiagnosticValues.lift_same;apply R.erase_guard|intro].
 apply S.bind_refines;[apply SourceDiagnosticDeclarationValues.value_refines;exact Same|intro].
 apply S.bind_refines;[apply structural_refines;exact Same|intro].
 apply S.bind_refines;[destruct(Name_mem(cv_name cv)CoreNative.natDivModNames);[apply SourceDiagnosticWf.check_refines;exact Same|apply S.ret_refines]|intro;apply S.ret_refines].
Qed.
End SourceDiagnosticNat.
Print Assumptions SourceDiagnosticNat.check_refines.
