(** Iota firing preserves actual deferred constructor/former/RHS reads,
    comparison order, full constructor certificates and exact failures.
    Trusted mode skips only the source certificate branch. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex LevelCompare IotaExecution CachedFireCheck
 SourceDiagnosticState SourceDiagnosticStored SourceDiagnosticFire
 SourcePromiseState SourcePromiseCore SourcePromiseEffects SourcePromiseStored SourcePromiseIotaChecks
 SourcePromiseBranch SourcePromiseReductionQueries.
Import ListNotations BlockInstallation IotaExecution.
Unset Implicit Arguments.
Module SourcePromiseFire.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module E:=SourcePromiseEffects.
Module I:=SourcePromiseIotaChecks.
Module B:=SourcePromiseBranch.
Module G:=SourcePromiseReductionQueries.
Module D:=SourceDiagnosticFire.
Module DS:=SourceDiagnosticState.
Definition apps e args:=S.ret(mkAppN e args).
Definition levelsI rule lps us ctorLps:S.CheckCM(list Level):=S.ret(match rr_fire rule with
 |FireNested levels _=>map(UniverseCompare.subst lps us)levels
 |FirePlain=>map(fun p=>UniverseCompare.subst lps us(LParam p))ctorLps end).
Definition paramsI rule lps us args recParams:S.CheckCM(list Expr):=match rr_fire rule with
 |FireNested _ pins=>I.pinArgsI lps us(firstn recParams args)(recParams-1)pins
 |FirePlain=>S.ret(firstn(rr_ctorParams rule)args)end.
Definition levelListI left right:=S.bind(E.levelList left right)(E.fueled UniverseMismatch).
Definition tailI r d ctor levels major recParams ctorParams args ctorArgs:S.CheckCM bool:=
 S.bind(SourcePromiseStored.types ctor levels)(fun ty=>
 S.bind(I.fullI r d ty ctorArgs)(fun cert=>if cert then
 I.indexI r d major recParams ctorParams ty ctorArgs(skipn recParams(firstn major args))else S.ret false)).
Definition fireCheckI mode r d cv major recParams rule ctor ctorVal levels ctorLevels args ctorArgs:S.CheckCM bool:=
 if verifiedChecks mode then
 S.bind(levelsI rule(cv_lparams cv)levels(cv_lparams ctorVal))(fun compared=>
 B.choose(G.case3 rule ctorVal compared)
 (S.bind(levelListI ctorLevels compared)(fun levelOk=>if levelOk then
 S.bind(paramsI rule(cv_lparams cv)levels args recParams)(fun comparedArgs=>
 S.bind(I.defEqListI r d(firstn(rr_ctorParams rule)ctorArgs)comparedArgs)(fun paramsOk=>if paramsOk then
 tailI r d ctor ctorLevels major recParams(rr_ctorParams rule)args ctorArgs else S.ret false))else S.ret false))
 (S.ret true))else S.ret true.
Definition stored mode r d recName cv major recParams rules levels args ctor ctorLevels ctorArgs found:S.CheckCM(option Expr):=match found with
 |Some(CICtor ctorVal _ _)=>match find(fun rule=>Name_eqb(rr_ctor rule)ctor)rules with
 |Some rule=>if length ctorArgs=?rr_ctorParams rule+rr_nfields rule then
 S.bind(fireCheckI mode r d cv major recParams rule ctor ctorVal levels ctorLevels args ctorArgs)(fun ok=>if ok then
 S.bind(SourcePromiseStored.rules recName ctor levels)(fun rhs=>
 S.bind(apps rhs(firstn recParams args++skipn(rr_ctorParams rule)ctorArgs))(fun red=>S.ret(Some red)))else S.ret None)
 else S.ret None|None=>S.ret None end|_=>S.ret None end.
Definition preparedI mode r d recName cv major recParams rules levels args subject:S.CheckCM(option Expr):=match getAppFn subject with
 |EConst ctor ctorLevels=>S.bind(S.constant ctor)(stored mode r d recName cv major recParams rules levels args ctor ctorLevels(getAppArgs subject))
 |_=>S.ret None end.
Definition sourceStored mode r fe d recName cv major recParams rules levels args ctor ctorLevels ctorArgs found:DS.CheckCM(option Expr):=match found with
 |Some(CICtor ctorVal _ _)=>match find(fun rule=>Name_eqb(rr_ctor rule)ctor)rules with
 |Some rule=>if length ctorArgs=?rr_ctorParams rule+rr_nfields rule then
 DS.bind(D.fireCheckI mode r fe d cv major recParams rule ctor ctorVal levels ctorLevels args ctorArgs)(fun ok=>if ok then
 DS.bind(SourceDiagnosticStored.rules fe recName ctor levels)(fun rhs=>
 DS.bind(D.apps rhs(firstn recParams args++skipn(rr_ctorParams rule)ctorArgs))(fun red=>DS.ret(Some red)))else DS.ret None)
 else DS.ret None|None=>DS.ret None end|_=>DS.ret None end.
Theorem levels_same fe rule lps levels ctorLps:S.Same fe(levelsI rule lps levels ctorLps)(D.levelsI rule lps levels ctorLps).
Proof. intro cache;reflexivity. Qed.
Theorem params_same fe rule lps levels args recParams:S.Same fe(paramsI rule lps levels args recParams)(D.paramsI rule lps levels args recParams).
Proof. unfold paramsI,D.paramsI;destruct(rr_fire rule);[apply S.ret_same|apply I.pins_refine]. Qed.
Theorem list_same fe left right:S.Same fe(levelListI left right)(D.levelListI left right).
Proof. unfold levelListI,D.levelListI;apply S.bind_same;[apply E.levelList_same|intro;apply E.fueled_same]. Qed.
Theorem tail_same fe r q d ctor levels major recParams ctorParams args ctorArgs:C.Related fe r q->
 S.Same fe(tailI r d ctor levels major recParams ctorParams args ctorArgs)(D.tailI q fe d ctor levels major recParams ctorParams args ctorArgs).
Proof.
 intro Same;unfold tailI,D.tailI;apply S.bind_same;[apply SourcePromiseStored.types_same|intro ty].
 apply S.bind_same;[apply I.full_refines;exact Same|intros[];[apply I.index_refines;exact Same|apply S.ret_same]].
Qed.
Theorem fire_same fe mode r q d cv major recParams rule ctor ctorVal levels ctorLevels args ctorArgs:C.Related fe r q->
 S.Same fe(fireCheckI mode r d cv major recParams rule ctor ctorVal levels ctorLevels args ctorArgs)
 (D.fireCheckI mode q fe d cv major recParams rule ctor ctorVal levels ctorLevels args ctorArgs).
Proof.
 intro Same;unfold fireCheckI,D.fireCheckI;destruct(verifiedChecks mode);[|apply S.ret_same].
 apply S.bind_same;[apply levels_same|intro compared].
 apply B.source;[apply G.case_exact| |apply S.ret_same].
 apply S.bind_same;[apply list_same|intros[];[|apply S.ret_same]].
 apply S.bind_same;[apply params_same|intro comparedArgs].
 apply S.bind_same;[apply I.list_refines;exact Same|intros[];[apply tail_same;exact Same|apply S.ret_same]].
Qed.
Theorem stored_same fe mode r q d recName cv major recParams rules levels args ctor ctorLevels ctorArgs found:C.Related fe r q->
 S.Same fe(stored mode r d recName cv major recParams rules levels args ctor ctorLevels ctorArgs found)
 (sourceStored mode q fe d recName cv major recParams rules levels args ctor ctorLevels ctorArgs found).
Proof.
 intro Same;unfold stored,sourceStored;destruct found as[ci|];[destruct ci|];try apply S.ret_same.
 destruct(find(fun rule=>Name_eqb(rr_ctor rule)ctor)rules)as[rule|];[|apply S.ret_same].
 destruct(length ctorArgs=?rr_ctorParams rule+rr_nfields rule);[|apply S.ret_same].
 apply S.bind_same;[apply fire_same;exact Same|intros[];[|apply S.ret_same]].
 apply S.bind_same;[apply SourcePromiseStored.rules_same|intro rhs].
 apply S.bind_same;[intro cache;reflexivity|intro;apply S.ret_same].
Qed.
Theorem prepared_same fe mode r q d recName cv major recParams rules levels args subject:C.Related fe r q->
 S.Same fe(preparedI mode r d recName cv major recParams rules levels args subject)
 (D.preparedI mode q fe d recName cv major recParams rules levels args subject).
Proof.
 intro Same;unfold preparedI,D.preparedI;destruct(getAppFn subject)as[bi|fi ann|u|ctor ctorLevels|a b|a b|a b|ty value body|literal|name j value];try apply S.ret_same.
 change(S.Same fe(S.bind(S.constant ctor)(stored mode r d recName cv major recParams rules levels args ctor ctorLevels(getAppArgs subject)))
 (DS.bind(DS.ret(SourceIndex.find fe ctor))(sourceStored mode q fe d recName cv major recParams rules levels args ctor ctorLevels(getAppArgs subject)))).
 apply S.bind_same;[apply S.constant_same|intro;apply stored_same;exact Same].
Qed.
End SourcePromiseFire.
Print Assumptions SourcePromiseFire.fire_same.
Print Assumptions SourcePromiseFire.prepared_same.
