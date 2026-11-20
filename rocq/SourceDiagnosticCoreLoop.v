(** Complete rich head-normalization step and bounded self-tail loop.
    Only recursive calls consume knot fuel; loop exhaustion retains the
    distinct source internal-error payload. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax BlockInstall CoreReduction SpinalReduction CachedCoreStep CachedCoreLoop
 ScanTypes SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticSyntax SourceDiagnosticHeadReduction.
Import ListNotations BlockInstallation SpinalReduction.
Unset Implicit Arguments.
Module SourceDiagnosticCoreLoop.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module H:=SourceDiagnosticHeadReduction.
Local Opaque CoreReduction.whnfCoreLoopFuel.
Definition scrutineeI r(cheap:bool)d e:=if cheap then C.whnfCore r true d e else C.whnf r d e.
Definition stepI mode r fe cheap d e:S.CheckCM Step:=match e with
  |ESort _|EFVar _ _|EForall _ _|ELam _ _|EConst _ _|ELit _=>S.ret(Done e)
  |EApp _ _=>S.bind(C.whnfCore r cheap d(getAppFn e))(fun v=>
    H.whnfAppI mode r fe d v(getAppArgs e))
  |EProj sn i pe=>S.bind(scrutineeI r cheap d pe)(fun c=>
    S.bind(H.reduceProjCoreI mode r fe d sn i c)(fun red=>
      S.ret(match red with Some e'=>Continue e'|None=>Done e end)))
  |ELet _ v b=>S.bind(SourceDiagnosticSyntax.inst1 b v 0)(fun e'=>S.ret(Continue e'))
  |EBVar _=>S.lift(R.fail Unsupported CoreReductionUnsupported(ScanTypes.bytes("whnf beyond the supported fragment"%string))) end.

Fixpoint loop mode r fe cheap d budget e:S.CheckCM Expr:=match budget with
 |0=>S.lift(R.fail Internal CoreWhnfLoopFuel(ScanTypes.bytes("fuel exhausted: whnfCore loop"%string)))
 |S n=>S.bind(stepI mode r fe cheap d e)(fun st=>match st with
 |Done v=>S.ret v|Continue next=>loop mode r fe cheap d n next end)end.
Definition body mode r fe cheap d e:=loop mode r fe cheap d CoreReduction.whnfCoreLoopFuel e.
Theorem scrutinee_refines r q cheap d e:C.Related r q->S.Refines(scrutineeI r cheap d e)(CachedCoreStep.scrutineeI q cheap d e).
Proof.
 intro Same;unfold scrutineeI,CachedCoreStep.scrutineeI;destruct cheap;[apply(C.related_whnfCore r q Same)|apply(C.related_whnf r q Same)].
Qed.
Theorem step_refines mode r q fe cheap d e:C.Related r q->S.Refines(stepI mode r fe cheap d e)(CachedCoreStep.stepI mode q fe cheap d e).
Proof.
 intro Same;destruct e;try(apply S.ret_refines);cbn[stepI CachedCoreStep.stepI].
 - intro s;reflexivity.
 - apply S.bind_refines;[apply(C.related_whnfCore r q Same)|intro;apply H.app_refines;exact Same].
 - apply S.bind_refines;[apply SourceDiagnosticSyntax.inst1_refines|intro;apply S.ret_refines].
 - apply S.bind_refines;[apply scrutinee_refines;exact Same|intro c].
   apply S.bind_refines;[apply H.projection_refines;exact Same|intro;apply S.ret_refines].
Qed.
Theorem loop_refines mode r q fe cheap d budget:C.Related r q->forall e,
 S.Refines(loop mode r fe cheap d budget e)(CachedCoreLoop.loopI mode q fe cheap d budget e).
Proof.
 intro Same;induction budget;intro e;[intro s;reflexivity|].
 cbn[loop CachedCoreLoop.loopI];apply S.bind_refines;[apply step_refines;exact Same|intros[v|next];[apply S.ret_refines|apply IHbudget]].
Qed.
Theorem body_refines mode r q fe cheap d e:C.Related r q->
 S.Refines(body mode r fe cheap d e)(CachedCoreLoop.bodyI mode q fe cheap d e).
Proof. intro Same;apply loop_refines;exact Same. Qed.
End SourceDiagnosticCoreLoop.
Print Assumptions SourceDiagnosticCoreLoop.body_refines.
