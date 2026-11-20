(** Complete source errors for lazy stored type/value/rule lookup. Successful
    results alone enter the same memo tables; missing rule and wrong recursor
    remain different public diagnostics despite their shared erased tag. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax BlockInstall SourceIndex CachedMap CachedMemo CachedState CachedStored
 ScanTypes SourceDiagnosticResult SourceDiagnosticState.
Import ListNotations BlockInstallation CachedState.
Unset Implicit Arguments.
Module SourceDiagnosticStored.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Definition internal{A}message:R.Result A:=R.fail Internal UnresolvedConstant(ScanTypes.bytes message).
Definition typeAt(find:Name->option ConstantInfo)(key:ConstKey):R.Result Expr:=let '(n,us):=key in
 match find n with Some ci=>let cv:=toConstantVal ci in R.ret(instantiateLevels(cv_lparams cv)us(cv_type cv))
 |None=>internal("constTyAtM: unknown constant"%string)end.
Definition valueAt(find:Name->option ConstantInfo)(key:ConstKey):R.Result Expr:=let '(n,us):=key in
 match find n with Some(CIDefn cv v _)=>R.ret(instantiateLevels(cv_lparams cv)us v)
 |_=>internal("constValAtM: not a stored definition"%string)end.
Definition rhsAt(lookup:Name->option ConstantInfo)(key:RuleKey):R.Result Expr:=let '(c,j,us):=key in
 match lookup c with Some(CIRec cv _ _ rules)=>match find(fun r=>Name_eqb(rr_ctor r)j)rules with
 |Some rule=>R.ret(instantiateLevels(cv_lparams cv)us(rr_rhs rule))
 |None=>internal("ruleRhsAtM: no rule for constructor"%string)end
 |_=>internal("ruleRhsAtM: not a stored recursor"%string)end.
Definition memo{K A}(eqK:forall x y:K,{x=y}+{x<>y})(compute:K->R.Result A)(m:list(K*A))k:R.Result(A*list(K*A)):=
 match CachedMap.get eqK m k with Some v=>R.ret(v,m)
 |None=>R.bind(compute k)(fun v=>R.ret(v,CachedMap.put eqK m k v))end.
Definition types fe n us:S.CheckCM Expr:=fun s=>R.bind(memo constKeyDec(typeAt(SourceIndex.find fe))(constTyAt s)(n,us))
 (fun p=>R.ret(fst p,CachedStored.setTypes s(snd p))).
Definition values fe n us:S.CheckCM Expr:=fun s=>R.bind(memo constKeyDec(valueAt(SourceIndex.find fe))(constValAt s)(n,us))
 (fun p=>R.ret(fst p,CachedStored.setValues s(snd p))).
Definition rules fe c j us:S.CheckCM Expr:=fun s=>R.bind(memo ruleKeyDec(rhsAt(SourceIndex.find fe))(ruleRhsAt s)(c,j,us))
 (fun p=>R.ret(fst p,CachedStored.setRules s(snd p))).
Theorem type_erasure lookup key:R.erase(typeAt lookup key)=CachedStored.typeAt lookup key.
Proof. destruct key as[n us];unfold typeAt,CachedStored.typeAt;destruct(lookup n);reflexivity. Qed.
Theorem value_erasure lookup key:R.erase(valueAt lookup key)=CachedStored.valueAt lookup key.
Proof. destruct key as[n us];unfold valueAt,CachedStored.valueAt;destruct(lookup n)as[ci|];[destruct ci|];reflexivity. Qed.
Theorem rhs_erasure lookup key:R.erase(rhsAt lookup key)=CachedStored.rhsAt lookup key.
Proof.
 destruct key as[[c j]us];unfold rhsAt,CachedStored.rhsAt;destruct(lookup c)as[ci|];[destruct ci|];try reflexivity.
 destruct(find(fun r=>Name_eqb(rr_ctor r)j)rules0);reflexivity.
Qed.
Theorem memo_erasure K A(eqK:forall x y:K,{x=y}+{x<>y})(compute:K->R.Result A)(erased:K->Result A)m k:
 (forall key,R.erase(compute key)=erased key)->R.erase(memo eqK compute m k)=CachedMemo.run eqK erased m k.
Proof.
 intro Same;unfold memo,CachedMemo.run;destruct(CachedMap.get eqK m k);[reflexivity|].
 rewrite R.erase_bind,Same;reflexivity.
Qed.
Theorem types_refine fe n us:S.Refines(types fe n us)(CachedStored.constTyAtM fe n us).
Proof.
 intro s;unfold S.erase,types,CachedStored.constTyAtM;rewrite R.erase_bind.
 rewrite(memo_erasure _ _ constKeyDec(typeAt(SourceIndex.find fe))(CachedStored.typeAt(SourceIndex.find fe))_ _(type_erasure _));reflexivity.
Qed.
Theorem values_refine fe n us:S.Refines(values fe n us)(CachedStored.constValAtM fe n us).
Proof.
 intro s;unfold S.erase,values,CachedStored.constValAtM;rewrite R.erase_bind.
 rewrite(memo_erasure _ _ constKeyDec(valueAt(SourceIndex.find fe))(CachedStored.valueAt(SourceIndex.find fe))_ _(value_erasure _));reflexivity.
Qed.
Theorem rules_refine fe c j us:S.Refines(rules fe c j us)(CachedStored.ruleRhsAtM fe c j us).
Proof.
 intro s;unfold S.erase,rules,CachedStored.ruleRhsAtM;rewrite R.erase_bind.
 rewrite(memo_erasure _ _ ruleKeyDec(rhsAt(SourceIndex.find fe))(CachedStored.rhsAt(SourceIndex.find fe))_ _(rhs_erasure _));reflexivity.
Qed.
End SourceDiagnosticStored.
Print Assumptions SourceDiagnosticStored.types_refine.
Print Assumptions SourceDiagnosticStored.values_refine.
Print Assumptions SourceDiagnosticStored.rules_refine.
