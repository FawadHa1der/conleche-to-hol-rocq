(** Actual native Nat definitions preserve their old-view recursive
    checks, post-overlay structural/WF guards, full diagnostics and final
    local push. No source index is captured in the executed query program. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import Syntax BlockInstall CoreNative NatOperationChecks SourceIndex SourceIndexBelow SourceCheckerSplit
 CachedNatPins SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticNat
 SourcePromiseState SourcePromiseCore SourcePromiseDeclarationValues SourcePromiseNatQueries SourcePromiseWf
 SourcePromiseGuardQueries SourcePromiseReductionQueries SourcePromiseQueryGuard SourcePromiseOverlayQueries
 SourcePromiseIndexQueries SourcePromiseReadBind SourcePromiseMappedState SourcePromiseLocalIndex.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourcePromiseThinNat.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module R:=SourceDiagnosticResult.
Module M:=SourcePromiseMappedState.
Module L:=SourcePromiseLocalIndex.
Module DS:=SourceDiagnosticState.
Fixpoint certify r equations:S.CheckCM bool:=match equations with
 |[]=>S.ret true|(a,b)::rest=>S.bind(C.defeq r 2 a b)(fun ok=>if ok then certify r rest else S.ret false)end.
Definition equations r c found:S.CheckCM unit:=match found with
 |Some(CIDefn _ value _)=>S.bind(certify r(map(fun ab=>(NatOperationChecks.substConst0 c value(fst ab),NatOperationChecks.substConst0 c value(snd ab)))(NatOperationChecks.natOpEquations 0 c)))
 (fun ok=>S.lift(R.guard ok Unsupported NativeNatUnsupported(SourceDiagnosticNat.named("nonstandard structural Nat operation ("%string)c(")"%string))))
 |_=>S.lift(R.fail Internal NativeNatUnsupported(SourceDiagnosticNat.named("structural Nat operation not stored ("%string)c(")"%string)))end.
Definition structural r added c:S.CheckCM unit:=if Name_mem c CoreNative.natOpNames then
 S.bind(SourcePromiseQueryGuard.guard(SourcePromiseOverlayQueries.withOverlay bool added(SourcePromiseGuardQueries.andThen(SourcePromiseNatQueries.guard c)(SourcePromiseReductionQueries.all SourcePromiseNatQueries.stored(NatOperationChecks.natOpDeps c))))
 Unsupported NativeNatUnsupported(SourceDiagnosticNat.named("nonstandard structural Nat operation environment ("%string)c(")"%string)))(fun _=>
 S.bind(S.reads(SourcePromiseOverlayQueries.withOverlay(option ConstantInfo)added(SourcePromiseIndexQueries.constant c)))(equations r c))else S.ret tt.
Definition check r pins cv value hint:=
 S.bind(SourcePromiseDeclarationValues.constant r cv)(fun _=>
 S.bind(S.lift(R.guard(Name_mem(cv_name cv)CoreNative.natOpNames||Name_mem(cv_name cv)CoreNative.natDivModNames)Internal NativeNatUnsupported
 (SourceDiagnosticNat.named("definition "%string)(cv_name cv)(" reached the ordinary step"%string))))(fun _=>
 S.bind(SourcePromiseDeclarationValues.value r SourceCheckerSplit.DefinitionValue cv value)(fun _=>
 let ci:=CIDefn cv value hint in
 S.bind(structural r[ci](cv_name cv))(fun _=>
 S.bind(if Name_mem(cv_name cv)CoreNative.natDivModNames then SourcePromiseWf.check r pins[ci](cv_name cv)else S.ret tt)(fun _=>S.ret[ci]))))).
Definition sourceEquations r c found:DS.CheckCM unit:=match found with
 |Some(CIDefn _ value _)=>DS.bind(SourceDiagnosticNat.certify r(map(fun ab=>(NatOperationChecks.substConst0 c value(fst ab),NatOperationChecks.substConst0 c value(snd ab)))(NatOperationChecks.natOpEquations 0 c)))
 (fun ok=>DS.lift(R.guard ok Unsupported NativeNatUnsupported(SourceDiagnosticNat.named("nonstandard structural Nat operation ("%string)c(")"%string))))
 |_=>DS.lift(R.fail Internal NativeNatUnsupported(SourceDiagnosticNat.named("structural Nat operation not stored ("%string)c(")"%string)))end.
Theorem certify_same fe r q eqs:C.Related fe r q->S.Same fe(certify r eqs)(SourceDiagnosticNat.certify q eqs).
Proof.
 intro Same;induction eqs as[|[a b]rest IH];[apply S.ret_same|].
 cbn[certify SourceDiagnosticNat.certify];apply S.bind_same;[apply(C.related_defeq fe r q Same)|intros[];[exact IH|apply S.ret_same]].
Qed.
Theorem equations_same fe r q c found:C.Related fe r q->S.Same fe(equations r c found)(sourceEquations q c found).
Proof.
 intro Same;unfold equations,sourceEquations;destruct found as[ci|];[destruct ci|];try apply S.lift_same.
 apply S.bind_same;[apply certify_same;exact Same|intro;apply S.lift_same].
Qed.
Theorem structural_same fe r q added c:C.Related fe r q->SourceIndexBelow.Below fe->
 S.Same fe(structural r added c)(SourceDiagnosticNat.structural q fe(SourceIndex.overlay fe added)c).
Proof.
 intros Same Below;unfold structural,SourceDiagnosticNat.structural;destruct(Name_mem c CoreNative.natOpNames);[|apply S.ret_same].
 apply S.bind_same.
 - apply SourcePromiseQueryGuard.same;rewrite SourcePromiseOverlayQueries.exact;[rewrite SourcePromiseGuardQueries.and_exact,SourcePromiseNatQueries.guard_exact,SourcePromiseNatQueries.dependencies_exact;reflexivity|exact Below].
 - intro;change(S.Same fe(S.bind(S.reads(SourcePromiseOverlayQueries.withOverlay(option ConstantInfo)added(SourcePromiseIndexQueries.constant c)))(equations r c))
   (sourceEquations q c(SourceIndex.find(SourceIndex.overlay fe added)c))).
   eapply(SourcePromiseReadBind.exact(option ConstantInfo)unit fe(SourcePromiseOverlayQueries.withOverlay(option ConstantInfo)added(SourcePromiseIndexQueries.constant c))
    (SourceIndex.find(SourceIndex.overlay fe added)c)(equations r c)(sourceEquations q c)).
   + rewrite SourcePromiseOverlayQueries.exact;[reflexivity|exact Below].
   + intro;apply equations_same;exact Same.
Qed.
Theorem check_same fe r q pins cv value hint:C.Related fe r q->SourceIndexBelow.Below fe->
 M.Mapped (list ConstantInfo)SourceIndex.Indexed fe(L.extend fe)(check r pins cv value hint)(SourceDiagnosticNat.check q pins fe cv value hint).
Proof.
 intros Same Below;unfold check,SourceDiagnosticNat.check.
 apply M.bind_same;[apply SourcePromiseDeclarationValues.constant_same;exact Same|intro].
 apply M.bind_same;[apply S.lift_same|intro].
 apply M.bind_same;[apply SourcePromiseDeclarationValues.value_same;exact Same|intro].
 apply M.bind_same;[apply structural_same;assumption|intro].
 apply M.bind_same;[destruct(Name_mem(cv_name cv)CoreNative.natDivModNames);[apply SourcePromiseWf.check_same;assumption|apply S.ret_same]|intro;apply M.ret_same].
Qed.
End SourcePromiseThinNat.
