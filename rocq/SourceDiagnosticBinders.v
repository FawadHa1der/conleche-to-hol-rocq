(** Diagnostic-preserving full-grade binder telescopes. Fuel exhaustion
    hands the residual binder to recursive inference, exactly as the source;
    a non-sort reports the source error through the common sort operation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax CachedBinderInference CachedBinderFront
 SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticBinders.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module X:=SourceDiagnosticSyntax.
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

Theorem out_lams_refines stk:forall d j cur,S.Refines(lamsOutI d stk j cur)(CachedBinderInference.lamsOutI d stk j cur).
Proof.
 induction stk as[|ty stk IH];intros;[apply S.ret_refines|].
 cbn[lamsOutI CachedBinderInference.lamsOutI];apply S.bind_refines;[apply X.range_refines|intro;apply IH].
Qed.
Theorem out_pis_refines stk:forall v,S.Refines(pisOutI stk v)(CachedBinderInference.pisOutI stk v).
Proof. induction stk;intro v;[apply S.ret_refines|apply IHstk]. Qed.
Theorem leaf_lams_refines r q d t k fvs stk:C.Related r q->
 S.Refines(lamsLeafI r d t k fvs stk)(CachedBinderInference.lamsLeafI q d t k fvs stk).
Proof.
 intro Same;unfold lamsLeafI,CachedBinderInference.lamsLeafI.
 apply S.bind_refines;[apply X.reverse_refines|intro ob].
 apply S.bind_refines;[apply(C.related_infer r q Same)|intro bt].
 apply S.bind_refines;[apply X.range_refines|intro cur;apply out_lams_refines].
Qed.
Theorem leaf_pis_refines r q d t k fvs stk:C.Related r q->
 S.Refines(pisLeafI r d t k fvs stk)(CachedBinderInference.pisLeafI q d t k fvs stk).
Proof.
 intro Same;unfold pisLeafI,CachedBinderInference.pisLeafI.
 apply S.bind_refines;[apply X.reverse_refines|intro ob].
 apply S.bind_refines;[apply(C.related_infer r q Same)|intro bt].
 apply S.bind_refines;[apply C.sort_refines;exact Same|intro v].
 apply S.bind_refines;[apply out_pis_refines|intro;apply S.ret_refines].
Qed.
Theorem lams_refines r q d fuel:C.Related r q->forall t k fvs stk,
 S.Refines(lamsI r d fuel t k fvs stk)(CachedBinderInference.lamsI q d fuel t k fvs stk).
Proof.
 intro Same;induction fuel as[|fuel IH];intros t k fvs stk;[apply leaf_lams_refines;exact Same|].
 destruct t;try(apply leaf_lams_refines;exact Same).
 cbn[lamsI CachedBinderInference.lamsI];apply S.bind_refines;[apply X.reverse_refines|intro tyo].
 apply S.bind_refines;[apply(C.related_infer r q Same)|intro tty].
 apply S.bind_refines;[apply C.sort_refines;exact Same|intro;apply IH].
Qed.
Theorem pis_refines r q d fuel:C.Related r q->forall t k fvs stk,
 S.Refines(pisI r d fuel t k fvs stk)(CachedBinderInference.pisI q d fuel t k fvs stk).
Proof.
 intro Same;induction fuel as[|fuel IH];intros t k fvs stk;[apply leaf_pis_refines;exact Same|].
 destruct t;try(apply leaf_pis_refines;exact Same).
 cbn[pisI CachedBinderInference.pisI];apply S.bind_refines;[apply X.reverse_refines|intro tyo].
 apply S.bind_refines;[apply(C.related_infer r q Same)|intro tty].
 apply S.bind_refines;[apply C.sort_refines;exact Same|intro;apply IH].
Qed.
Definition lambda r peel d ty body:S.CheckCM Expr:=S.bind(C.infer r d ty)(fun tty=>
 S.bind(C.ensureSort r d tty)(fun _=>lamsI r d peel body 1[EFVar d ty][ty])).
Definition pi r peel d ty body:S.CheckCM Expr:=S.bind(C.infer r d ty)(fun tty=>
 S.bind(C.ensureSort r d tty)(fun u=>pisI r d peel body 1[EFVar d ty][u])).
Theorem lambda_refines r q peel d ty body:C.Related r q->
 S.Refines(lambda r peel d ty body)(CachedBinderFront.lambda q peel d ty body).
Proof.
 intro Same;unfold lambda,CachedBinderFront.lambda;apply S.bind_refines;[apply(C.related_infer r q Same)|intro tty].
 apply S.bind_refines;[apply C.sort_refines;exact Same|intro;apply lams_refines;exact Same].
Qed.
Theorem pi_refines r q peel d ty body:C.Related r q->
 S.Refines(pi r peel d ty body)(CachedBinderFront.pi q peel d ty body).
Proof.
 intro Same;unfold pi,CachedBinderFront.pi;apply S.bind_refines;[apply(C.related_infer r q Same)|intro tty].
 apply S.bind_refines;[apply C.sort_refines;exact Same|intro;apply pis_refines;exact Same].
Qed.
End SourceDiagnosticBinders.
Print Assumptions SourceDiagnosticBinders.lambda_refines.
Print Assumptions SourceDiagnosticBinders.pi_refines.
