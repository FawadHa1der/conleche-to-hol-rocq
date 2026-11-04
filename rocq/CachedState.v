(** Source Cached/StateC.lean, state and eager-tower transactions.
    The six plain fields are grouped into ModeMemos without changing which
    fields are saved, cleared, or retained. Maps use finite-map value semantics.
    StateT is over the error monad: failure returns no successor state. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SyntaxEquality BlockInstall CachedMap.
Import ListNotations.
Unset Implicit Arguments.
Module CachedState.
Import BlockInstallation.
Definition ConstKey:=(Name*list Level)%type.
Definition RuleKey:=(Name*Name*list Level)%type.
Definition InstKey:=(Expr*list Expr*nat)%type.
Definition constKeyDec:forall x y:ConstKey,{x=y}+{x<>y}.
Proof. decide equality;[apply list_eq_dec;apply level_eq_dec|apply name_eq_dec]. Defined.
Definition ruleKeyDec:forall x y:RuleKey,{x=y}+{x<>y}.
Proof. decide equality;[apply list_eq_dec;apply level_eq_dec|decide equality;apply name_eq_dec]. Defined.
Definition instKeyDec:forall x y:InstKey,{x=y}+{x<>y}.
Proof. decide equality;[apply Nat.eq_dec|decide equality;[apply list_eq_dec;apply expr_eq_dec|apply expr_eq_dec]]. Defined.
Definition levelPairDec:forall x y:Level*Level,{x=y}+{x<>y}.
Proof. decide equality;apply level_eq_dec. Defined.
Record ModeMemos:=mkModeMemos{
  whnfCoreC:list(Expr*Expr);whnfCoreCheapC:list(Expr*Expr);whnfC:list(Expr*Expr);
  inferC:list(Expr*Expr);inferIOC:list(Expr*Expr);defeqC:list((Expr*Expr)*bool)
}.
Definition emptyMode:=mkModeMemos[][][][][][].
Record CState:=mkCState{
  constTyAt:list(ConstKey*Expr);constValAt:list(ConstKey*Expr);ruleRhsAt:list(RuleKey*Expr);
  modeMemos:ModeMemos;lsimpC:list(Level*Level);lnzC:list(Level*bool);
  eqvC:list((Level*Level)*bool);instC:list(InstKey*Expr);eagerMemos:ModeMemos
}.
Definition empty:=mkCState[][][]emptyMode[][][][]emptyMode.
Definition flushed s:=mkCState[][][]emptyMode(lsimpC s)(lnzC s)(eqvC s)[]emptyMode.
Definition withModes s plain eager:=mkCState(constTyAt s)(constValAt s)(ruleRhsAt s)
  plain(lsimpC s)(lnzC s)(eqvC s)(instC s)eager.
Definition enterEager (eager:bool) s:=if eager then(None,s)else(Some(modeMemos s),withModes s(eagerMemos s)emptyMode).
Definition leaveEager s saved:=match saved with None=>s|Some plain=>withModes s plain(modeMemos s)end.
Definition CheckCM A:=CState->Result(A*CState).
Definition retC {A}(a:A):CheckCM A:=fun s=>ret(a,s).
Definition bindC {A B}(x:CheckCM A)(f:A->CheckCM B):CheckCM B:=
  fun s=>bind(x s)(fun p=>f(fst p)(snd p)).
Definition flushC:CheckCM unit:=fun s=>ret(tt,flushed s).
Definition withEagerMemos {A} eager(x:CheckCM A):CheckCM A:=fun s=>
  let '(saved,start):=enterEager eager s in
  bind(x start)(fun p=>ret(fst p,leaveEager(snd p)saved)).
Definition modeIndependent s:=
  (constTyAt s,constValAt s,ruleRhsAt s,lsimpC s,lnzC s,eqvC s,instC s).
Lemma flushed_idempotent:forall s,flushed(flushed s)=flushed s.
Proof. reflexivity. Qed.
Lemma flushed_levels:forall s,(lsimpC(flushed s),lnzC(flushed s),eqvC(flushed s))=(lsimpC s,lnzC s,eqvC s).
Proof. reflexivity. Qed.
Lemma eager_roundtrip:forall eager s,let '(saved,start):=enterEager eager s in leaveEager start saved=s.
Proof. intros[]s;destruct s;reflexivity. Qed.
Lemma enter_independent:forall eager s,modeIndependent(snd(enterEager eager s))=modeIndependent s.
Proof. intros[]s;reflexivity. Qed.
Lemma leave_independent:forall s saved,modeIndependent(leaveEager s saved)=modeIndependent s.
Proof. intros s[];reflexivity. Qed.
Theorem eager_success:forall A eager(x:CheckCM A)s saved start a out,
  enterEager eager s=(saved,start) ->x start=ret(a,out) ->
  withEagerMemos eager x s=ret(a,leaveEager out saved).
Proof. intros;unfold withEagerMemos;rewrite H,H0;reflexivity. Qed.
Theorem eager_failure:forall A eager(x:CheckCM A)s saved start error,
  enterEager eager s=(saved,start) ->x start=inl error ->withEagerMemos eager x s=inl error.
Proof. intros;unfold withEagerMemos;rewrite H,H0;reflexivity. Qed.
Theorem eager_nested:forall A(x:CheckCM A)s,withEagerMemos true x s=x s.
Proof. intros;unfold withEagerMemos;cbn[enterEager];destruct(x s)as[error|[a out]];reflexivity. Qed.
Theorem plain_preserved:forall A(x:CheckCM A)s a out,
  withEagerMemos false x s=ret(a,out) ->modeMemos out=modeMemos s.
Proof.
  intros A x s a out h;unfold withEagerMemos in h;cbn[enterEager]in h.
  destruct(x(withModes s(eagerMemos s)emptyMode))as[error|[b post]];[discriminate|].
  inversion h;reflexivity.
Qed.
End CachedState.
Print Assumptions CachedState.eager_roundtrip.
Print Assumptions CachedState.plain_preserved.
