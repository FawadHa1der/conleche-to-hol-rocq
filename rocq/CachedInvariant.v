(** Source CSOK: mode memos are backed by a common pure fuel at every depth
    where their expression keys are well scoped. Stored data, level results
    and bulk substitutions have their independent value invariants. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall MajorPreparation CoreReduction CoreDefEq CoreKnot
  CachedMap CachedState CachedStored CachedLevels CachedBulk CachedEntry.
Import ListNotations.
Unset Implicit Arguments.
Module CachedInvariant.
Import BlockInstallation CachedState CachedEntry.
Definition unaryCall field r env d e:=match field with
  |Core=>CoreReduction.whnfCore r false env d e
  |Cheap=>CoreReduction.whnfCore r true env d e
  |Whnf=>CoreReduction.whnf r env d e
  |Infer=>CoreReduction.infer r env d e
  |InferIO=>CoreReduction.inferIO r env d e end.
Definition UnaryBacked mode env field e v:=exists fuel,forall d,
  MajorPreparation.wscopedB d e=true ->unaryCall field(CoreKnot.pureKnot mode fuel)env d e=ret v.
Definition BoolBacked mode env(p:Expr*Expr)b:=exists fuel,forall d,
  MajorPreparation.wscopedB d(fst p)=true ->MajorPreparation.wscopedB d(snd p)=true ->
  CoreReduction.defeq(CoreKnot.pureKnot mode fuel)env d(fst p)(snd p)=ret b.
Record ModeOK mode env mm:Prop:=mkModeOK{
  unaryOK:forall field,CachedMap.Valid(UnaryBacked mode env field)(getMode field mm);
  boolOK:CachedMap.Valid(BoolBacked mode env)(defeqC mm)
}.
Fixpoint isNonZero l:=match l with
  |LZero|LParam _=>false|LSucc _=>true|LMax l r=>isNonZero l || isNonZero r|LIMax _ r=>isNonZero r end.
Definition NonzeroOK s:=CachedMap.Valid(fun l b=>b=isNonZero l)(lnzC s).
Record CSOK mode env s:Prop:=mkCSOK{
  stored:CachedStored.Valid(Env_find env)s;
  levels:CachedLevels.Valid s;
  nonzero:NonzeroOK s;
  instantiation:CachedBulk.InstValid(instC s);
  plain:ModeOK mode env(modeMemos s);
  eager:ModeOK(CoreDefEq.toEager mode)env(eagerMemos s)
}.
Theorem empty_mode:forall mode env,ModeOK mode env emptyMode.
Proof. intros;constructor;[intros[];constructor|constructor]. Qed.
Theorem empty_state:forall mode env,CSOK mode env empty.
Proof.
  intros;constructor.
  - constructor;constructor.
  - apply CachedLevels.empty_valid.
  - constructor.
  - constructor.
  - apply empty_mode.
  - apply empty_mode.
Qed.
Theorem flush:forall mode env oldMode oldEnv s,CSOK oldMode oldEnv s ->CSOK mode env(flushed s).
Proof.
  intros mode env oldMode oldEnv s hs;constructor.
  - apply CachedStored.flush_valid.
  - apply CachedLevels.flush_valid;exact(levels _ _ _ hs).
  - exact(nonzero _ _ _ hs).
  - constructor.
  - apply empty_mode.
  - apply empty_mode.
Qed.
Lemma modes:forall mode env s plain' eager',CSOK mode env s ->
  ModeOK mode env plain' ->ModeOK(CoreDefEq.toEager mode)env eager' ->CSOK mode env(withModes s plain' eager').
Proof.
  intros mode env s p e hs hp he;constructor;try assumption.
  - destruct(stored _ _ _ hs);constructor;assumption.
  - destruct(levels _ _ _ hs);constructor;assumption.
  - exact(nonzero _ _ _ hs).
  - exact(instantiation _ _ _ hs).
Qed.
Theorem enter:forall mode env s,CSOK mode env s ->
  CSOK(CoreDefEq.toEager mode)env(snd(enterEager(CoreDefEq.eager mode)s)).
Proof.
  intros mode env s hs;destruct mode;cbn[CoreDefEq.eager CoreDefEq.toEager enterEager snd];try exact hs;
    constructor;try(destruct(stored _ _ _ hs);constructor;assumption);
    try(destruct(levels _ _ _ hs);constructor;assumption);
    try exact(nonzero _ _ _ hs);try exact(instantiation _ _ _ hs);
    try exact(eager _ _ _ hs);apply empty_mode.
Qed.
Theorem leave:forall mode env s post,CSOK mode env s ->CSOK(CoreDefEq.toEager mode)env post ->
  CSOK mode env(leaveEager post(fst(enterEager(CoreDefEq.eager mode)s))).
Proof.
  intros mode env s post hs hp;destruct mode;cbn[CoreDefEq.eager CoreDefEq.toEager enterEager fst leaveEager];try exact hp;
    constructor;try(destruct(stored _ _ _ hp);constructor;assumption);
    try(destruct(levels _ _ _ hp);constructor;assumption);
    try exact(nonzero _ _ _ hp);try exact(instantiation _ _ _ hp);
    try exact(plain _ _ _ hs);exact(plain _ _ _ hp).
Qed.
Theorem eager_transaction:forall A mode env(x:CheckCM A)s,
  CSOK mode env s ->
  (forall start,CSOK(CoreDefEq.toEager mode)env start ->forall v post,
    x start=ret(v,post) ->CSOK(CoreDefEq.toEager mode)env post) ->
  forall v out,withEagerMemos(CoreDefEq.eager mode)x s=ret(v,out) ->CSOK mode env out.
Proof.
  intros A mode env x s hs hx v out hr;unfold withEagerMemos in hr.
  pose proof(enter mode env s hs)as he.
  destruct(enterEager(CoreDefEq.eager mode)s)as[saved start]eqn:hen;cbn[snd]in he.
  destruct(x start)as[error|[w post]]eqn:hrun;[discriminate|].
  inversion hr;subst;pose proof(leave mode env s post hs(hx start he v post hrun))as hl.
  rewrite hen in hl;exact hl.
Qed.
Theorem unary_hit:forall mode env mm field e v,ModeOK mode env mm ->
  CachedMap.get SyntaxEquality.expr_eq_dec(getMode field mm)e=Some v ->UnaryBacked mode env field e v.
Proof. intros;apply(CachedMap.get_valid SyntaxEquality.expr_eq_dec _ _ (unaryOK _ _ _ H field)e v H0). Qed.
Theorem bool_hit:forall mode env mm a b v,ModeOK mode env mm ->
  CachedMap.get exprPairDec(defeqC mm)(a,b)=Some v ->BoolBacked mode env(a,b)v.
Proof. intros;apply(CachedMap.get_valid exprPairDec _ _ (boolOK _ _ _ H)(a,b)v H0). Qed.
End CachedInvariant.
Print Assumptions CachedInvariant.flush.
Print Assumptions CachedInvariant.eager_transaction.
