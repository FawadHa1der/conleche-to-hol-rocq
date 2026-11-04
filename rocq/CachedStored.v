(** Exact stored-constant and rule memo wrappers of Cached/StateC.lean.
    The ignored name-index arguments carry the same Name values. ErrorKind
    Internal is retained; source display strings are abstracted to an error
    site as elsewhere in the port. These proofs require a valid memo, which
    flushing establishes before an environment transition. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceIndexPrefix CachedMap CachedMemo CachedState.
Import ListNotations.
Unset Implicit Arguments.
Module CachedStored.
Import BlockInstallation CachedState.
Definition typeAt(find:Name->option ConstantInfo)(key:ConstKey):Result Expr:=
  let '(n,us):=key in match find n with
  | Some ci=>let cv:=toConstantVal ci in ret(instantiateLevels(cv_lparams cv)us(cv_type cv))
  | None=>fail Internal UnresolvedConstant end.
Definition valueAt(find:Name->option ConstantInfo)(key:ConstKey):Result Expr:=
  let '(n,us):=key in match find n with
  | Some(CIDefn cv v _)=>ret(instantiateLevels(cv_lparams cv)us v)
  | _=>fail Internal UnresolvedConstant end.
Definition rhsAt(lookup:Name->option ConstantInfo)(key:RuleKey):Result Expr:=
  let '(c,j,us):=key in match lookup c with
  | Some(CIRec cv _ _ rules)=>match find(fun r=>Name_eqb(rr_ctor r)j)rules with
    |Some r=>ret(instantiateLevels(cv_lparams cv)us(rr_rhs r))|None=>fail Internal UnresolvedConstant end
  | _=>fail Internal UnresolvedConstant end.
Definition setTypes s m:=mkCState m(constValAt s)(ruleRhsAt s)(modeMemos s)
  (lsimpC s)(lnzC s)(eqvC s)(instC s)(eagerMemos s).
Definition setValues s m:=mkCState(constTyAt s)m(ruleRhsAt s)(modeMemos s)
  (lsimpC s)(lnzC s)(eqvC s)(instC s)(eagerMemos s).
Definition setRules s m:=mkCState(constTyAt s)(constValAt s)m(modeMemos s)
  (lsimpC s)(lnzC s)(eqvC s)(instC s)(eagerMemos s).
Definition constTyAtM fe n us:CheckCM Expr:=fun s=>
  bind(CachedMemo.run constKeyDec(typeAt(SourceIndex.find fe))(constTyAt s)(n,us))
    (fun p=>ret(fst p,setTypes s(snd p))).
Definition constValAtM fe n us:CheckCM Expr:=fun s=>
  bind(CachedMemo.run constKeyDec(valueAt(SourceIndex.find fe))(constValAt s)(n,us))
    (fun p=>ret(fst p,setValues s(snd p))).
Definition ruleRhsAtM fe c j us:CheckCM Expr:=fun s=>
  bind(CachedMemo.run ruleKeyDec(rhsAt(SourceIndex.find fe))(ruleRhsAt s)(c,j,us))
    (fun p=>ret(fst p,setRules s(snd p))).
Record Valid lookup s:Prop:=mkValid{
  typesValid:CachedMemo.Valid(typeAt lookup)(constTyAt s);
  valuesValid:CachedMemo.Valid(valueAt lookup)(constValAt s);
  rulesValid:CachedMemo.Valid(rhsAt lookup)(ruleRhsAt s)
}.
Theorem flush_valid:forall lookup s,Valid lookup(flushed s).
Proof. intros;constructor;apply CachedMap.empty_valid. Qed.
Definition erase{A}(r:Result(A*CState)):Result A:=bind r(fun p=>ret(fst p)).
Lemma erase_map:forall K A(eqK:forall x y:K,{x=y}+{x<>y})(compute:K->Result A)m k put,
  erase(bind(CachedMemo.run eqK compute m k)(fun p=>ret(fst p,put(snd p))))=
  CachedMemo.erase(CachedMemo.run eqK compute m k).
Proof. intros;destruct(CachedMemo.run eqK compute m k)as[error|[v out]];reflexivity. Qed.
Theorem types_correct:forall fe s n us,Valid(SourceIndex.find fe)s ->
  erase(constTyAtM fe n us s)=typeAt(SourceIndex.find fe)(n,us).
Proof. intros fe s n us hv;unfold constTyAtM;rewrite erase_map;apply CachedMemo.correct;exact(typesValid _ _ hv). Qed.
Theorem values_correct:forall fe s n us,Valid(SourceIndex.find fe)s ->
  erase(constValAtM fe n us s)=valueAt(SourceIndex.find fe)(n,us).
Proof. intros fe s n us hv;unfold constValAtM;rewrite erase_map;apply CachedMemo.correct;exact(valuesValid _ _ hv). Qed.
Theorem rules_correct:forall fe s c j us,Valid(SourceIndex.find fe)s ->
  erase(ruleRhsAtM fe c j us s)=rhsAt(SourceIndex.find fe)(c,j,us).
Proof. intros fe s c j us hv;unfold ruleRhsAtM;rewrite erase_map;apply CachedMemo.correct;exact(rulesValid _ _ hv). Qed.
Theorem types_preserve:forall fe s n us v out,Valid(SourceIndex.find fe)s ->
  constTyAtM fe n us s=ret(v,out) ->Valid(SourceIndex.find fe)out.
Proof.
  intros fe s n us v out hv hr;unfold constTyAtM in hr.
  destruct(CachedMemo.run constKeyDec(typeAt(SourceIndex.find fe))(constTyAt s)(n,us))as[error|[w mp]]eqn:h;
    [discriminate|];inversion hr;subst;constructor;cbn[setTypes constTyAt constValAt ruleRhsAt].
  - eapply CachedMemo.preserves;[exact(typesValid _ _ hv)|exact h].
  - exact(valuesValid _ _ hv).
  - exact(rulesValid _ _ hv).
Qed.
Theorem values_preserve:forall fe s n us v out,Valid(SourceIndex.find fe)s ->
  constValAtM fe n us s=ret(v,out) ->Valid(SourceIndex.find fe)out.
Proof.
  intros fe s n us v out hv hr;unfold constValAtM in hr.
  destruct(CachedMemo.run constKeyDec(valueAt(SourceIndex.find fe))(constValAt s)(n,us))as[error|[w mp]]eqn:h;
    [discriminate|];inversion hr;subst;constructor;cbn[setValues constTyAt constValAt ruleRhsAt].
  - exact(typesValid _ _ hv).
  - eapply CachedMemo.preserves;[exact(valuesValid _ _ hv)|exact h].
  - exact(rulesValid _ _ hv).
Qed.
Theorem rules_preserve:forall fe s c j us v out,Valid(SourceIndex.find fe)s ->
  ruleRhsAtM fe c j us s=ret(v,out) ->Valid(SourceIndex.find fe)out.
Proof.
  intros fe s c j us v out hv hr;unfold ruleRhsAtM in hr.
  destruct(CachedMemo.run ruleKeyDec(rhsAt(SourceIndex.find fe))(ruleRhsAt s)(c,j,us))as[error|[w mp]]eqn:h;
    [discriminate|];inversion hr;subst;constructor;cbn[setRules constTyAt constValAt ruleRhsAt].
  - exact(typesValid _ _ hv).
  - exact(valuesValid _ _ hv).
  - eapply CachedMemo.preserves;[exact(rulesValid _ _ hv)|exact h].
Qed.
Lemma type_ext:forall f g,(forall n,f n=g n) ->forall k,typeAt f k=typeAt g k.
Proof. intros f g h[n us];unfold typeAt;rewrite h;reflexivity. Qed.
Lemma value_ext:forall f g,(forall n,f n=g n) ->forall k,valueAt f k=valueAt g k.
Proof. intros f g h[n us];unfold valueAt;rewrite h;reflexivity. Qed.
Lemma rhs_ext:forall f g,(forall n,f n=g n) ->forall k,rhsAt f k=rhsAt g k.
Proof. intros f g h[[c j]us];unfold rhsAt;rewrite h;reflexivity. Qed.
Theorem prefix_types:forall env k s n us,NoDup(map ci_name(env_consts env)) ->
  Valid(SourceIndex.find(SourceIndex.restrictTo(SourceIndex.make env)k))s ->
  erase(constTyAtM(SourceIndex.restrictTo(SourceIndex.make env)k)n us s)=
    typeAt(Env_find(SourceIndexPrefix.prefix env k))(n,us).
Proof. intros;rewrite types_correct by assumption;apply type_ext;apply SourceIndexPrefix.find_prefix;assumption. Qed.
Theorem prefix_values:forall env k s n us,NoDup(map ci_name(env_consts env)) ->
  Valid(SourceIndex.find(SourceIndex.restrictTo(SourceIndex.make env)k))s ->
  erase(constValAtM(SourceIndex.restrictTo(SourceIndex.make env)k)n us s)=
    valueAt(Env_find(SourceIndexPrefix.prefix env k))(n,us).
Proof. intros;rewrite values_correct by assumption;apply value_ext;apply SourceIndexPrefix.find_prefix;assumption. Qed.
Theorem prefix_rules:forall env k s c j us,NoDup(map ci_name(env_consts env)) ->
  Valid(SourceIndex.find(SourceIndex.restrictTo(SourceIndex.make env)k))s ->
  erase(ruleRhsAtM(SourceIndex.restrictTo(SourceIndex.make env)k)c j us s)=
    rhsAt(Env_find(SourceIndexPrefix.prefix env k))(c,j,us).
Proof. intros;rewrite rules_correct by assumption;apply rhs_ext;apply SourceIndexPrefix.find_prefix;assumption. Qed.
End CachedStored.
Print Assumptions CachedStored.prefix_rules.
Print Assumptions CachedStored.rules_preserve.
