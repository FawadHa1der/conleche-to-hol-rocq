(** Native Nat installation guards retain every actual dependency read.
    Stored-shape probes follow the source post-overlay order and pure
    arity/type guards do not query unselected branches. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall CoreLiterals CoreNative NatOperationChecks SourceIndex
 CachedNatPins CachedWfPins SourcePromiseQueryProgram SourcePromiseGuardQueries SourcePromiseReductionQueries.
Import ListNotations CoreLiterals CoreNative NatOperationChecks.
Unset Implicit Arguments.
Module SourcePromiseNatQueries.
Module Q:=SourcePromiseQueryProgram.
Module G:=SourcePromiseGuardQueries.
Module J:=SourcePromiseReductionQueries.
Module D:=CachedNatPins.
Definition monomorphic n:=G.test n(fun found=>match found with
 |Some(CIDefn cv _ _)=>match cv_lparams cv with []=>true|_=>false end|_=>false end).
Definition guard c:=G.andThen(G.andThen G.natSupport(J.all monomorphic(natOpDeps c)))
 (if Name_eqb c natBeqName||Name_eqb c natBleName||Name_mem c natDivModNames then
 G.andThen(G.test boolTrueName(fun found=>monoConstType found(EConst boolName[])))
 (G.test boolFalseName(fun found=>monoConstType found(EConst boolName[])))else Q.ret bool true).
Definition cod c e:=if Name_eqb c natBeqName||Name_eqb c natBleName then
 G.andThen(Q.ret bool(eqExpr e(EConst boolName[])))(G.test boolName(fun found=>monoConstType found(ESort(LSucc LZero))))
 else Q.ret bool(eqExpr e(EConst natName[])).
Definition pinned c ty:=if Name_eqb c natPredName then
 match ty with EForall dom body=>G.andThen(Q.ret bool(eqExpr dom(EConst natName[])))(cod c body)|_=>Q.ret bool false end
 else match ty with EForall dom(EForall dom2 body)=>
 G.andThen(Q.ret bool(eqExpr dom(EConst natName[])&&eqExpr dom2(EConst natName[])))(cod c body)|_=>Q.ret bool false end.
Definition stored n:=Q.constant bool n(fun found=>match found with
 |Some(CIDefn cv _ _)=>G.andThen(Q.ret bool(match cv_lparams cv with []=>true|_=>false end))(pinned n(cv_type cv))
 |_=>Q.ret bool false end).
Theorem guard_exact fe c:Q.interpret bool(guard c)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.guard fe c.
Proof.
 unfold guard,D.guard;rewrite !G.and_exact,G.nat_exact,J.all_exact.
 destruct(Name_eqb c natBeqName||Name_eqb c natBleName||Name_mem c natDivModNames);[rewrite G.and_exact|];reflexivity.
Qed.
Theorem cod_exact fe c e:Q.interpret bool(cod c e)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.cod fe c e.
Proof. unfold cod,D.cod;destruct(Name_eqb c natBeqName||Name_eqb c natBleName);[rewrite G.and_exact|];reflexivity. Qed.
Theorem pinned_exact fe c ty:Q.interpret bool(pinned c ty)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.pinned fe c ty.
Proof.
 unfold pinned,D.pinned;destruct(Name_eqb c natPredName);destruct ty;try reflexivity.
 - rewrite G.and_exact,cod_exact;reflexivity.
 - destruct ty2;try reflexivity;rewrite G.and_exact,cod_exact;reflexivity.
Qed.
Theorem stored_exact fe n:Q.interpret bool(stored n)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.stored fe n.
Proof.
 unfold stored,D.stored;cbn[Q.interpret];destruct(SourceIndex.find fe n)as[ci|];[destruct ci|];try reflexivity.
 rewrite G.and_exact,pinned_exact;reflexivity.
Qed.
Theorem dependencies_exact fe ns:Q.interpret bool(J.all stored ns)(SourceIndex.find fe)(SourceIndex.rawTable fe)=forallb(D.stored fe)ns.
Proof. rewrite J.all_exact;apply CachedWfPins.all_equal;intro;apply stored_exact. Qed.
End SourcePromiseNatQueries.
Print Assumptions SourcePromiseNatQueries.guard_exact.
Print Assumptions SourcePromiseNatQueries.dependencies_exact.
