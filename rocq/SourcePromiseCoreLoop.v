(** The complete head-normalization loop with actual deferred queries.
    Only recursive core entries consume knot fuel; the self-tail loop
    retains its separate bound and exact exhaustion diagnostic. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax BlockInstall CoreReduction SpinalReduction ScanTypes SourceDiagnosticResult SourceDiagnosticCoreLoop
 SourcePromiseState SourcePromiseCore SourcePromiseSyntax SourcePromiseHeadReduction.
Import ListNotations BlockInstallation SpinalReduction.
Unset Implicit Arguments.
Module SourcePromiseCoreLoop.
Module R:=SourceDiagnosticResult.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module H:=SourcePromiseHeadReduction.
Local Opaque CoreReduction.whnfCoreLoopFuel.
Definition scrutineeI r(cheap:bool)d e:=if cheap then C.whnfCore r true d e else C.whnf r d e.
Definition stepI mode r cheap d e:S.CheckCM Step:=match e with
  |ESort _|EFVar _ _|EForall _ _|ELam _ _|EConst _ _|ELit _=>S.ret(Done e)
  |EApp _ _=>S.bind(C.whnfCore r cheap d(getAppFn e))(fun v=>
    H.whnfAppI mode r d v(getAppArgs e))
  |EProj sn i pe=>S.bind(scrutineeI r cheap d pe)(fun c=>
    S.bind(H.reduceProjCoreI mode r d sn i c)(fun red=>
      S.ret(match red with Some e'=>Continue e'|None=>Done e end)))
  |ELet _ v b=>S.bind(SourcePromiseSyntax.inst1 b v 0)(fun e'=>S.ret(Continue e'))
  |EBVar _=>S.lift(R.fail Unsupported CoreReductionUnsupported(ScanTypes.bytes("whnf beyond the supported fragment"%string))) end.

Fixpoint loop mode r cheap d budget e:S.CheckCM Expr:=match budget with
 |0=>S.lift(R.fail Internal CoreWhnfLoopFuel(ScanTypes.bytes("fuel exhausted: whnfCore loop"%string)))
 |S n=>S.bind(stepI mode r cheap d e)(fun st=>match st with
 |Done v=>S.ret v|Continue next=>loop mode r cheap d n next end)end.
Definition body mode r cheap d e:=loop mode r cheap d CoreReduction.whnfCoreLoopFuel e.
Theorem scrutinee_refines fe r q cheap d e:C.Related fe r q->S.Same fe(scrutineeI r cheap d e)(SourceDiagnosticCoreLoop.scrutineeI q cheap d e).
Proof.
 intro Same;unfold scrutineeI,SourceDiagnosticCoreLoop.scrutineeI;destruct cheap;[apply(C.related_whnfCore fe r q Same)|apply(C.related_whnf fe r q Same)].
Qed.
Theorem step_refines fe mode r q cheap d e:C.Related fe r q->S.Same fe(stepI mode r cheap d e)(SourceDiagnosticCoreLoop.stepI mode q fe cheap d e).
Proof.
 intro Same;destruct e;try(apply S.ret_same);cbn[stepI SourceDiagnosticCoreLoop.stepI].
 - intro s;reflexivity.
 - apply S.bind_same;[apply(C.related_whnfCore fe r q Same)|intro;apply H.app_same;exact Same].
 - apply S.bind_same;[apply scrutinee_refines;exact Same|intro c].
   apply S.bind_same;[apply H.projection_same;exact Same|intro;apply S.ret_same].
Qed.
Theorem loop_refines fe mode r q cheap d budget:C.Related fe r q->forall e,
 S.Same fe(loop mode r cheap d budget e)(SourceDiagnosticCoreLoop.loop mode q fe cheap d budget e).
Proof.
 intro Same;induction budget;intro e;[intro s;reflexivity|].
 cbn[loop SourceDiagnosticCoreLoop.loop];apply S.bind_same;[apply step_refines;exact Same|intros[v|next];[apply S.ret_same|apply IHbudget]].
Qed.
Theorem body_refines fe mode r q cheap d e:C.Related fe r q->
 S.Same fe(body mode r cheap d e)(SourceDiagnosticCoreLoop.body mode q fe cheap d e).
Proof. intro Same;apply loop_refines;exact Same. Qed.
End SourcePromiseCoreLoop.
Print Assumptions SourcePromiseCoreLoop.body_refines.
