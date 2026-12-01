(** Deferred block operations preserve the complete diagnostic state.
    Their environment is supplied by query interpretation, including all
    recursive calls; generated rule inference retains both flushes. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import Syntax BlockInstall ScanTypes SourceIndex
 SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticBlockOps SourceDiagnosticCore
 SourcePromiseState SourcePromiseCore SourcePromiseExecutable SourcePromiseQueryProgram.
Unset Implicit Arguments.
Module SourcePromiseBlockOps.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module R:=SourceDiagnosticResult.
Module D:=SourceDiagnosticBlockOps.
Record Ops:=mkOps{
 opInfer:nat->Expr->S.CheckCM Expr;
 opDefEq:nat->Expr->Expr->S.CheckCM bool;
 opEnsureSort:nat->Expr->S.CheckCM Level;
 opWhnf:nat->Expr->S.CheckCM Expr}.
Record Related fe(r:Ops)(q:D.Ops):Prop:=mkRelated{
 related_infer:forall env d e,S.Same fe(opInfer r d e)(D.opInfer q env d e);
 related_defeq:forall env d a b,S.Same fe(opDefEq r d a b)(D.opDefEq q env d a b);
 related_sort:forall env d e,S.Same fe(opEnsureSort r d e)(D.opEnsureSort q env d e);
 related_whnf:forall env d e,S.Same fe(opWhnf r d e)(D.opWhnf q env d e)}.
Definition shared mode fuel:=let r:=SourcePromiseExecutable.knot mode fuel in
 mkOps(C.infer r)(C.defeq r)(C.ensureSort r)(C.whnf r).
Definition rule mode fuel:=let ops:=shared mode fuel in
 mkOps(fun d e=>S.bind S.flush(fun _=>S.bind(opInfer ops d e)(fun t=>S.bind S.flush(fun _=>S.ret t))))
 (opDefEq ops)(opEnsureSort ops)(opWhnf ops).
Definition ret{A}(a:A):S.CheckCM A:=S.ret a.
Definition fail{A}kind site msg:S.CheckCM A:=S.lift(R.fail kind site msg).
Definition guard b kind site msg:=S.lift(R.guard b kind site msg).
Definition unwrap{A}kind site msg(o:option A):S.CheckCM A:=match o with Some a=>ret a|None=>fail kind site msg end.
Definition liftFueled site(o:option bool):=unwrap BlockInstallation.Exhausted site
 (ScanTypes.bytes("resource limit: fuel exhausted: level comparison"%string))o.
Declare Scope promise_block_scope.
Delimit Scope promise_block_scope with pb.
Notation "x <- a ;; b" := (S.bind a(fun x=>b))(at level 100,a at next level,right associativity):promise_block_scope.
Notation "a ;; b" := (S.bind a(fun _=>b))(at level 100,right associativity):promise_block_scope.
Lemma ret_same A fe(a:A):S.Same fe(ret a)(D.ret a).
Proof. apply S.ret_same. Qed.
Lemma fail_same A fe kind site msg:S.Same fe(@fail A kind site msg)(D.fail kind site msg).
Proof. apply S.lift_same. Qed.
Lemma guard_same fe b kind site msg:S.Same fe(guard b kind site msg)(D.guard b kind site msg).
Proof. apply S.lift_same. Qed.
Lemma unwrap_same A fe kind site msg(o:option A):S.Same fe(unwrap kind site msg o)(D.unwrap kind site msg o).
Proof. destruct o;first[apply ret_same|apply fail_same]. Qed.
Lemma fueled_same fe site o:S.Same fe(liftFueled site o)(D.liftFueled site o).
Proof. apply unwrap_same. Qed.
Theorem shared_related mode fuel fe:Related fe(shared mode fuel)(D.shared mode fuel fe).
Proof.
 pose proof(SourcePromiseExecutable.knot_related fuel mode fe)as Same.
 constructor;intros;cbn[shared D.shared opInfer opDefEq opEnsureSort opWhnf D.opInfer D.opDefEq D.opEnsureSort D.opWhnf];
 first[apply(C.related_infer _ _ _ Same)|apply(C.related_defeq _ _ _ Same)|apply C.sort_same;exact Same|apply(C.related_whnf _ _ _ Same)].
Qed.
Theorem rule_related mode fuel fe:Related fe(rule mode fuel)(D.rule mode fuel fe).
Proof.
 pose proof(shared_related mode fuel fe)as Same;constructor;intros;cbn[rule D.rule opInfer opDefEq opEnsureSort opWhnf D.opInfer D.opDefEq D.opEnsureSort D.opWhnf].
 - apply S.bind_same;[apply S.flush_same|intro].
   apply S.bind_same;[apply(related_infer _ _ _ Same)|intro].
   apply S.bind_same;[apply S.flush_same|intro;apply S.ret_same].
 - apply(related_defeq _ _ _ Same).
 - apply(related_sort _ _ _ Same).
 - apply(related_whnf _ _ _ Same).
Qed.
End SourcePromiseBlockOps.
Print Assumptions SourcePromiseBlockOps.rule_related.
