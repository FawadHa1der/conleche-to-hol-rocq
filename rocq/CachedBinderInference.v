(** Actual full-grade cached lambda/Pi telescope loops, their leaf handoff
    and outward reconstruction. The source's peel fuel is a batching bound;
    zero delegates to recursive inference rather than producing an error. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall CachedState CachedCoreCalls
  CachedPrimitiveSyntax CachedReverseBulk BinderAbstraction BinderInference.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBinderInference.
Import BlockInstallation CachedState CachedCoreCalls.
Definition ensureSortI r d e:CheckCM Level:=bindC(whnf r d e)(fun w=>match w with
  |ESort u=>retC u|_=>fun _=>fail Invalid FormerSort end).
Fixpoint lamsOutI d stk j cur:CheckCM Expr:=match stk with
  |[]=>retC cur|ty::stk=>bindC(CachedPrimitiveSyntax.abstractRangeM ty d j)(fun ty'=>
    lamsOutI d stk(j-1)(EForall ty' cur))end.
Definition lamsLeafI r d t k fvs stk:CheckCM Expr:=
  bindC(CachedReverseBulk.instListRevM t fvs 0)(fun ob=>
  bindC(infer r(d+k)ob)(fun bt=>
  bindC(CachedPrimitiveSyntax.abstractRangeM bt d k)(fun cur=>lamsOutI d stk(k-1)cur))).
Fixpoint lamsI r d fuel t k fvs stk:CheckCM Expr:=match fuel with
  |0=>lamsLeafI r d t k fvs stk
  |S fuel=>match t with
    |ELam ty body=>bindC(CachedReverseBulk.instListRevM ty fvs 0)(fun tyo=>
      bindC(infer r(d+k)tyo)(fun tty=>bindC(ensureSortI r(d+k)tty)(fun _=>
        lamsI r d fuel body(S k)(fvs++[EFVar(d+k)tyo])(tyo::stk))))
    |_=>lamsLeafI r d t k fvs stk end end.
Fixpoint pisOutI stk v:CheckCM Level:=match stk with
  |[]=>retC v|u::stk=>pisOutI stk(LIMax u v)end.
Definition pisLeafI r d t k fvs stk:CheckCM Expr:=
  bindC(CachedReverseBulk.instListRevM t fvs 0)(fun ob=>
  bindC(infer r(d+k)ob)(fun bt=>
  bindC(ensureSortI r(d+k)bt)(fun v=>
  bindC(pisOutI stk v)(fun iv=>retC(ESort iv))))).
Fixpoint pisI r d fuel t k fvs stk:CheckCM Expr:=match fuel with
  |0=>pisLeafI r d t k fvs stk
  |S fuel=>match t with
    |EForall ty body=>bindC(CachedReverseBulk.instListRevM ty fvs 0)(fun tyo=>
      bindC(infer r(d+k)tyo)(fun tty=>bindC(ensureSortI r(d+k)tty)(fun u=>
        pisI r d fuel body(S k)(fvs++[EFVar(d+k)tyo])(u::stk))))
    |_=>pisLeafI r d t k fvs stk end end.
Theorem lams_out:forall stk d j cur s,lamsOutI d stk j cur s=ret(BinderAbstraction.rebuild d stk j cur,s).
Proof.
  induction stk;intros;[reflexivity|].
  cbn[lamsOutI BinderAbstraction.rebuild];unfold bindC,CachedPrimitiveSyntax.abstractRangeM.
  rewrite CachedPrimitiveSyntax.range_correct;cbn[retC bind ret fst snd];apply IHstk.
Qed.
Theorem pis_out:forall stk v s,pisOutI stk v s=ret(BinderInference.pisOut stk v,s).
Proof. induction stk;intros;[reflexivity|apply IHstk]. Qed.
Theorem lams_leaf:forall r d t k fvs stk s,lamsLeafI r d t k fvs stk s=
  bindC(infer r(d+k)(ListInstantiation.ListInstantiation.instantiateList t(rev fvs)0))
    (fun bt=>retC(BinderAbstraction.rebuild d stk(k-1)(CachedPrimitiveSyntax.abstractRange d k bt 0)))s.
Proof.
  intros;unfold lamsLeafI,bindC;rewrite CachedReverseBulk.reverse_effect;cbn[bind ret fst snd].
  destruct(infer r(d+k)(ListInstantiation.ListInstantiation.instantiateList t(rev fvs)0)s)as[error|[bt post]];[reflexivity|].
  cbn[bind ret fst snd];unfold CachedPrimitiveSyntax.abstractRangeM.
  rewrite CachedPrimitiveSyntax.range_correct;cbn[retC bind ret fst snd];apply lams_out.
Qed.
Theorem pis_leaf:forall r d t k fvs stk s,pisLeafI r d t k fvs stk s=
  bindC(infer r(d+k)(ListInstantiation.ListInstantiation.instantiateList t(rev fvs)0))
    (fun bt=>bindC(ensureSortI r(d+k)bt)(fun v=>retC(ESort(BinderInference.pisOut stk v))))s.
Proof.
  intros;unfold pisLeafI,bindC;rewrite CachedReverseBulk.reverse_effect;cbn[bind ret fst snd].
  destruct(infer r(d+k)(ListInstantiation.ListInstantiation.instantiateList t(rev fvs)0)s)as[error|[bt post]];[reflexivity|].
  cbn[bind ret fst snd];destruct(ensureSortI r(d+k)bt post)as[error|[v post']];[reflexivity|].
  cbn[bind ret fst snd];rewrite pis_out;reflexivity.
Qed.
End CachedBinderInference.
Print Assumptions CachedBinderInference.lams_leaf.
Print Assumptions CachedBinderInference.pis_leaf.
