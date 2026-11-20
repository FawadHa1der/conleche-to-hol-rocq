(** Diagnostic shared operations for the actual indexed block stages.
    Generated-rule inference flushes at both environment transitions. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax BlockInstall SourceIndex CachedBlockOps
 SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticExecutable
 SourceDiagnosticValues ScanTypes.
Unset Implicit Arguments.
Module SourceDiagnosticBlockOps.
Import BlockInstallation.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module K:=CachedBlockOps.
Record Ops:=mkOps{
 opInfer:SourceIndex.Indexed->nat->Expr->S.CheckCM Expr;
 opDefEq:SourceIndex.Indexed->nat->Expr->Expr->S.CheckCM bool;
 opEnsureSort:SourceIndex.Indexed->nat->Expr->S.CheckCM Level;
 opWhnf:SourceIndex.Indexed->nat->Expr->S.CheckCM Expr}.
Record Related(r:Ops)(q:K.Ops):Prop:=mkRelated{
 related_infer:forall fe d e,S.Refines(opInfer r fe d e)(K.opInfer q fe d e);
 related_defeq:forall fe d a b,S.Refines(opDefEq r fe d a b)(K.opDefEq q fe d a b);
 related_sort:forall fe d e,S.Refines(opEnsureSort r fe d e)(K.opEnsureSort q fe d e);
 related_whnf:forall fe d e,S.Refines(opWhnf r fe d e)(K.opWhnf q fe d e)}.
Definition shared mode fuel fe:=let r:=SourceDiagnosticExecutable.knot mode fe fuel in
 mkOps(fun _=>C.infer r)(fun _=>C.defeq r)(fun _=>C.ensureSort r)(fun _=>C.whnf r).
Definition rule mode fuel fe:=let ops:=shared mode fuel fe in
 mkOps(fun _ d e=>S.bind S.flush(fun _=>S.bind(opInfer ops fe d e)(fun t=>S.bind S.flush(fun _=>S.ret t))))
 (opDefEq ops)(opEnsureSort ops)(opWhnf ops).
Definition ret{A}(a:A):S.CheckCM A:=S.ret a.
Definition fail{A}kind site msg:S.CheckCM A:=S.lift(R.fail kind site msg).
Definition guard b kind site msg:=S.lift(R.guard b kind site msg).
Definition unwrap{A}kind site msg(o:option A):S.CheckCM A:=match o with Some a=>ret a|None=>fail kind site msg end.
Definition liftFueled site(o:option bool):=unwrap Exhausted site
 (ScanTypes.bytes("resource limit: fuel exhausted: level comparison"%string))o.
Declare Scope diagnostic_block_scope.
Delimit Scope diagnostic_block_scope with db.
Notation "x <- a ;; b" := (S.bind a(fun x=>b))(at level 100,a at next level,right associativity):diagnostic_block_scope.
Notation "a ;; b" := (S.bind a(fun _=>b))(at level 100,right associativity):diagnostic_block_scope.
Lemma ret_refines A(a:A):S.Refines(ret a)(K.ret a).
Proof. apply S.ret_refines. Qed.
Lemma fail_refines A kind site msg:S.Refines(@fail A kind site msg)(K.fail kind site).
Proof. intro s;reflexivity. Qed.
Lemma guard_refines b kind site msg:S.Refines(guard b kind site msg)(K.guard b kind site).
Proof. apply SourceDiagnosticValues.lift_same,R.erase_guard. Qed.
Lemma unwrap_refines A kind site msg(o:option A):S.Refines(unwrap kind site msg o)(K.unwrap kind site o).
Proof. destruct o;intro s;reflexivity. Qed.
Lemma fueled_refines site o:S.Refines(liftFueled site o)(K.liftFueled site o).
Proof. apply unwrap_refines. Qed.
Theorem shared_related mode fuel fe:Related(shared mode fuel fe)(K.shared mode fuel fe).
Proof.
 pose proof(SourceDiagnosticExecutable.knot_related fuel mode fe)as Same.
 constructor;intros;cbn[shared K.shared opInfer opDefEq opEnsureSort opWhnf K.opInfer K.opDefEq K.opEnsureSort K.opWhnf];
 first[apply(C.related_infer _ _ Same)|apply(C.related_defeq _ _ Same)|apply C.sort_refines;exact Same|apply(C.related_whnf _ _ Same)].
Qed.
Theorem rule_related mode fuel fe:Related(rule mode fuel fe)(K.rule mode fuel fe).
Proof.
 pose proof(shared_related mode fuel fe)as Same;constructor;intros;cbn[rule K.rule opInfer opDefEq opEnsureSort opWhnf K.opInfer K.opDefEq K.opEnsureSort K.opWhnf].
 - apply S.bind_refines;[apply S.flush_refines|intro].
   apply S.bind_refines;[apply(related_infer _ _ Same)|intro].
   apply S.bind_refines;[apply S.flush_refines|intro;apply S.ret_refines].
 - apply(related_defeq _ _ Same).
 - apply(related_sort _ _ Same).
 - apply(related_whnf _ _ Same).
Qed.
End SourceDiagnosticBlockOps.
Print Assumptions SourceDiagnosticBlockOps.rule_related.
