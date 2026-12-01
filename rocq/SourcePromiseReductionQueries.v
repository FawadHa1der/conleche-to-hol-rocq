(** Exact deferred reads for constructor reduction guards. Repeated
    projection probes follow the source loop; short-circuit certificates
    do not read a constructor or former when an earlier guard fails. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex MajorPreparation IotaExecution
 CachedMajorGuards CachedFireCheck CachedProjectionReduction CachedReductionSyntax
 SourcePromiseQueryProgram SourcePromiseGuardQueries SourcePromiseIndexQueries.
Import ListNotations BlockInstallation IotaExecution.
Unset Implicit Arguments.
Module SourcePromiseReductionQueries.
Module Q:=SourcePromiseQueryProgram.
Module G:=SourcePromiseGuardQueries.
Module I:=SourcePromiseIndexQueries.
Fixpoint all{A}(test:A->Q.Program bool)(items:list A):Q.Program bool:=match items with
 |[]=>Q.ret bool true|item::rest=>G.andThen(test item)(all test rest)end.
Definition tower T count:=all(fun j=>Q.bind(option ProjEntry)bool(I.projection T j)(fun found=>Q.ret bool(isSome found)))(seq 0 count).
Definition andSlots ctor count levels:=all(fun j=>Q.bind(option ProjEntry)bool(I.projection MajorPreparation.andName j)(fun found=>Q.ret bool(match found with
 |Some entry=>Name_eqb(pe_ctor entry)ctor&&(pe_numParams entry=?count)&&(pe_numFields entry=?2)&&MajorPreparation.entryFireOk entry levels|None=>false end)))(seq 0 2).
Definition neverProp cv levels:Q.Program bool:=match getAppFn(piResult(cv_type cv))with
 |EConst T _=>Q.constant bool T(fun found=>Q.ret bool(match found with
 |Some(CIInd cvT caps)=>(length(cv_lparams cvT)=?length levels)&&capsNeverZero(cv_lparams cvT)levels caps|_=>false end))
 |_=>Q.ret bool false end.
Definition case3 rule cv levels:=G.andThen(Q.ret bool(negb(rr_k rule)))(Q.bind bool bool(neverProp cv levels)(fun value=>Q.ret bool(negb value))).
Definition arity e:Q.Program bool:=match getAppFn e with
 |EConst name levels=>Q.constant bool name(fun found=>Q.ret bool(match found with
 |Some(CIRec cv major _ _)=>Nat.eqb(CachedReductionSyntax.iotaNumArgs e 0)(major+1)&&Nat.eqb(length levels)(length(cv_lparams cv))|_=>false end))
 |_=>Q.ret bool false end.
Definition projectionCertificate(verified:bool)name(args:list Expr):Q.Program bool:=if verified then Q.constant bool name(fun found=>Q.ret bool(match found with
 |Some(CICtor cv _ _)=>isSome(IotaExecution.peelPis(length args)(cv_type cv))|_=>false end))else Q.ret bool true.
Definition select mode sn i subject:Q.Program(option Expr):=Q.bind(option ProjEntry)(option Expr)(I.projection sn i)(fun found=>match found with
 |Some entry=>match getAppFn subject with
 |EConst name levels=>let args:=getAppArgs subject in
 if Name_eqb name(pe_ctor entry)&&(i<?pe_numFields entry)&&
 (length args=?pe_numParams entry+pe_numFields entry)&&(length levels=?length(pe_levelParams entry))&&MajorPreparation.entryFireOk entry levels then
 Q.bind bool(option Expr)(projectionCertificate(verifiedChecks mode)name args)(fun ok=>Q.ret(option Expr)(if ok then Some(nth(pe_numParams entry+i)args(EBVar 0))else None))
 else Q.ret(option Expr)None|_=>Q.ret(option Expr)None end|None=>Q.ret(option Expr)None end).
Theorem all_exact A(test:A->Q.Program bool)items constants tables:
 Q.interpret bool(all test items)constants tables=forallb(fun item=>Q.interpret bool(test item)constants tables)items.
Proof. induction items;[reflexivity|cbn[all forallb];rewrite G.and_exact,IHitems;reflexivity]. Qed.
Theorem tower_exact fe T count:Q.interpret bool(tower T count)(SourceIndex.find fe)(SourceIndex.rawTable fe)=CachedMajorGuards.towerSlotsAllF fe T count.
Proof.
 unfold tower,CachedMajorGuards.towerSlotsAllF;rewrite all_exact.
 induction(seq 0 count);[reflexivity|cbn[forallb];rewrite Q.bind_interpret,I.projection_exact,IHl;reflexivity].
Qed.
Theorem and_exact fe ctor count levels:Q.interpret bool(andSlots ctor count levels)(SourceIndex.find fe)(SourceIndex.rawTable fe)=CachedMajorGuards.andRescueSlotsF fe ctor count levels.
Proof.
 unfold andSlots,CachedMajorGuards.andRescueSlotsF;rewrite all_exact.
 induction(seq 0 2);[reflexivity|cbn[forallb];rewrite Q.bind_interpret,I.projection_exact,IHl;reflexivity].
Qed.
Theorem never_exact fe cv levels:Q.interpret bool(neverProp cv levels)(SourceIndex.find fe)(SourceIndex.rawTable fe)=CachedFireCheck.neverPropF fe cv levels.
Proof. unfold neverProp,CachedFireCheck.neverPropF;destruct(getAppFn(piResult(cv_type cv)));reflexivity. Qed.
Theorem case_exact fe rule cv levels:Q.interpret bool(case3 rule cv levels)(SourceIndex.find fe)(SourceIndex.rawTable fe)=CachedFireCheck.case3F fe rule cv levels.
Proof. unfold case3,CachedFireCheck.case3F;rewrite G.and_exact,Q.bind_interpret,never_exact;reflexivity. Qed.
Theorem arity_exact fe e:Q.interpret bool(arity e)(SourceIndex.find fe)(SourceIndex.rawTable fe)=CachedReductionSyntax.iotaArityOk fe e.
Proof. unfold arity,CachedReductionSyntax.iotaArityOk;destruct(getAppFn e);reflexivity. Qed.
Theorem certificate_exact fe verified name args:Q.interpret bool(projectionCertificate verified name args)(SourceIndex.find fe)(SourceIndex.rawTable fe)=CachedProjectionReduction.projCertAtF fe verified name args.
Proof. destruct verified;reflexivity. Qed.
Theorem select_exact fe mode sn i subject:Q.interpret(option Expr)(select mode sn i subject)(SourceIndex.find fe)(SourceIndex.rawTable fe)=CachedProjectionReduction.select mode fe sn i subject.
Proof.
 unfold select,CachedProjectionReduction.select;rewrite Q.bind_interpret,I.projection_exact.
 destruct(SourceIndex.findProj fe sn i)as[entry|];[|reflexivity].
 destruct(getAppFn subject)as[bi|fi ann|u|name levels|a b|a b|a b|ty value body|literal|name j value];try reflexivity.
 destruct(Name_eqb name(pe_ctor entry)&&(i<?pe_numFields entry)&&
 (length(getAppArgs subject)=?pe_numParams entry+pe_numFields entry)&&(length levels=?length(pe_levelParams entry))&&MajorPreparation.entryFireOk entry levels);[|reflexivity].
 rewrite Q.bind_interpret,certificate_exact;reflexivity.
Qed.
End SourcePromiseReductionQueries.
Print Assumptions SourcePromiseReductionQueries.select_exact.
Print Assumptions SourcePromiseReductionQueries.case_exact.
