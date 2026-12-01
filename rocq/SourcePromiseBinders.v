(** Deferred-query binders preserves the full cached diagnostic source
    computation. Recursive entry relations will be discharged by the
    effectful knot; this component does not assume completed lookups. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax BlockInstall CoreInference ScanTypes
 SourceDiagnosticResult SourceDiagnosticBinders SourcePromiseState SourcePromiseCore SourcePromiseSyntax.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourcePromiseBinders.
Module R:=SourceDiagnosticResult.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module X:=SourcePromiseSyntax.
Fixpoint lamsOutI d stk j cur:S.CheckCM Expr:=match stk with
  |[]=>S.ret cur|ty::stk=>S.bind(X.abstractRange ty d j)(fun ty'=>
    lamsOutI d stk(j-1)(EForall ty' cur))end.
Definition lamsLeafI r d t k fvs stk:S.CheckCM Expr:=
  S.bind(X.reverse t fvs 0)(fun ob=>
  S.bind(C.infer r(d+k)ob)(fun bt=>
  S.bind(X.abstractRange bt d k)(fun cur=>lamsOutI d stk(k-1)cur))).
Fixpoint lamsI r d fuel t k fvs stk:S.CheckCM Expr:=match fuel with
  |0=>lamsLeafI r d t k fvs stk
  |S fuel=>match t with
    |ELam ty body=>S.bind(X.reverse ty fvs 0)(fun tyo=>
      S.bind(C.infer r(d+k)tyo)(fun tty=>S.bind(C.ensureSort r(d+k)tty)(fun _=>
        lamsI r d fuel body(S k)(fvs++[EFVar(d+k)tyo])(tyo::stk))))
    |_=>lamsLeafI r d t k fvs stk end end.
Fixpoint pisOutI stk v:S.CheckCM Level:=match stk with
  |[]=>S.ret v|u::stk=>pisOutI stk(LIMax u v)end.
Definition pisLeafI r d t k fvs stk:S.CheckCM Expr:=
  S.bind(X.reverse t fvs 0)(fun ob=>
  S.bind(C.infer r(d+k)ob)(fun bt=>
  S.bind(C.ensureSort r(d+k)bt)(fun v=>
  S.bind(pisOutI stk v)(fun iv=>S.ret(ESort iv))))).
Fixpoint pisI r d fuel t k fvs stk:S.CheckCM Expr:=match fuel with
  |0=>pisLeafI r d t k fvs stk
  |S fuel=>match t with
    |EForall ty body=>S.bind(X.reverse ty fvs 0)(fun tyo=>
      S.bind(C.infer r(d+k)tyo)(fun tty=>S.bind(C.ensureSort r(d+k)tty)(fun u=>
        pisI r d fuel body(S k)(fvs++[EFVar(d+k)tyo])(u::stk))))
    |_=>pisLeafI r d t k fvs stk end end.

Theorem out_lams_refines fe stk:forall d j cur,S.Same fe(lamsOutI d stk j cur)(SourceDiagnosticBinders.lamsOutI d stk j cur).
Proof.
 induction stk as[|ty stk IH];intros;[apply S.ret_same|].
 cbn[lamsOutI SourceDiagnosticBinders.lamsOutI];apply S.bind_same;[apply X.range_same|intro;apply IH].
Qed.
Theorem out_pis_refines fe stk:forall v,S.Same fe(pisOutI stk v)(SourceDiagnosticBinders.pisOutI stk v).
Proof. induction stk;intro v;[apply S.ret_same|apply IHstk]. Qed.
Theorem leaf_lams_refines fe r q d t k fvs stk:C.Related fe r q->
 S.Same fe(lamsLeafI r d t k fvs stk)(SourceDiagnosticBinders.lamsLeafI q d t k fvs stk).
Proof.
 intro Same;unfold lamsLeafI,SourceDiagnosticBinders.lamsLeafI.
 apply S.bind_same;[apply X.reverse_same|intro ob].
 apply S.bind_same;[apply(C.related_infer fe r q Same)|intro bt].
 apply S.bind_same;[apply X.range_same|intro cur;apply out_lams_refines].
Qed.
Theorem leaf_pis_refines fe r q d t k fvs stk:C.Related fe r q->
 S.Same fe(pisLeafI r d t k fvs stk)(SourceDiagnosticBinders.pisLeafI q d t k fvs stk).
Proof.
 intro Same;unfold pisLeafI,SourceDiagnosticBinders.pisLeafI.
 apply S.bind_same;[apply X.reverse_same|intro ob].
 apply S.bind_same;[apply(C.related_infer fe r q Same)|intro bt].
 apply S.bind_same;[apply C.sort_same;exact Same|intro v].
 apply S.bind_same;[apply out_pis_refines|intro;apply S.ret_same].
Qed.
Theorem lams_refines fe r q d fuel:C.Related fe r q->forall t k fvs stk,
 S.Same fe(lamsI r d fuel t k fvs stk)(SourceDiagnosticBinders.lamsI q d fuel t k fvs stk).
Proof.
 intro Same;induction fuel as[|fuel IH];intros t k fvs stk;[apply leaf_lams_refines;exact Same|].
 destruct t;try(apply leaf_lams_refines;exact Same).
 cbn[lamsI SourceDiagnosticBinders.lamsI];apply S.bind_same;[apply X.reverse_same|intro tyo].
 apply S.bind_same;[apply(C.related_infer fe r q Same)|intro tty].
 apply S.bind_same;[apply C.sort_same;exact Same|intro;apply IH].
Qed.
Theorem pis_refines fe r q d fuel:C.Related fe r q->forall t k fvs stk,
 S.Same fe(pisI r d fuel t k fvs stk)(SourceDiagnosticBinders.pisI q d fuel t k fvs stk).
Proof.
 intro Same;induction fuel as[|fuel IH];intros t k fvs stk;[apply leaf_pis_refines;exact Same|].
 destruct t;try(apply leaf_pis_refines;exact Same).
 cbn[pisI SourceDiagnosticBinders.pisI];apply S.bind_same;[apply X.reverse_same|intro tyo].
 apply S.bind_same;[apply(C.related_infer fe r q Same)|intro tty].
 apply S.bind_same;[apply C.sort_same;exact Same|intro;apply IH].
Qed.
Definition lambda r peel d ty body:S.CheckCM Expr:=S.bind(C.infer r d ty)(fun tty=>
 S.bind(C.ensureSort r d tty)(fun _=>lamsI r d peel body 1[EFVar d ty][ty])).
Definition pi r peel d ty body:S.CheckCM Expr:=S.bind(C.infer r d ty)(fun tty=>
 S.bind(C.ensureSort r d tty)(fun u=>pisI r d peel body 1[EFVar d ty][u])).
Theorem lambda_refines fe r q peel d ty body:C.Related fe r q->
 S.Same fe(lambda r peel d ty body)(SourceDiagnosticBinders.lambda q peel d ty body).
Proof.
 intro Same;unfold lambda,SourceDiagnosticBinders.lambda;apply S.bind_same;[apply(C.related_infer fe r q Same)|intro tty].
 apply S.bind_same;[apply C.sort_same;exact Same|intro;apply lams_refines;exact Same].
Qed.
Theorem pi_refines fe r q peel d ty body:C.Related fe r q->
 S.Same fe(pi r peel d ty body)(SourceDiagnosticBinders.pi q peel d ty body).
Proof.
 intro Same;unfold pi,SourceDiagnosticBinders.pi;apply S.bind_same;[apply(C.related_infer fe r q Same)|intro tty].
 apply S.bind_same;[apply C.sort_same;exact Same|intro;apply pis_refines;exact Same].
Qed.
End SourcePromiseBinders.
Print Assumptions SourcePromiseBinders.lambda_refines.
Print Assumptions SourcePromiseBinders.pi_refines.
