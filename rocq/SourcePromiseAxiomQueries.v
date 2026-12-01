(** Exact short-circuit standard-axiom and compiler-trust pin queries.
    Syntactic name guards run before the corresponding environment reads. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SyntaxEquality BasisSyntax SourceAxiomPins SourceTrustStage CoreNative
 SourceIndex CachedAxiomPins SourcePromiseQueryProgram SourcePromiseGuardQueries.
Import ListNotations SourceAxiomPins SourceTrustStage CoreNative.
Unset Implicit Arguments.
Module SourcePromiseAxiomQueries.
Module Q:=SourcePromiseQueryProgram.
Module G:=SourcePromiseGuardQueries.
Module B:=BasisSyntax.
Module D:=CachedAxiomPins.
Definition eqPresent:=G.test eqName(fun found=>match found with Some ci=>ci_eqb ci B.eqRaw|None=>false end).
Definition standard cv:=if Name_eqb(cv_name cv)propextName then
 G.andThen(G.andThen(G.andThen(G.andThen eqPresent
 (G.test iffName(fun found=>match found with Some(CIInd cvI _)=>matchesPin cvI(toConstantVal iffA)|_=>false end)))
 (G.test iffIntroName(fun found=>match found with Some(CICtor cvIi 2 2)=>matchesPin cvIi(toConstantVal iffIntroA)|_=>false end)))
 (G.test iffRecName(fun found=>match found with Some(CIRec cvIr 4 4 _)=>matchesPin cvIr(toConstantVal iffRecA)|_=>false end)))
 (Q.ret bool(matchesPin cv propextA))
 else if Name_eqb(cv_name cv)choiceName then
 G.andThen(G.andThen(G.andThen
 (G.test nonemptyName(fun found=>match found with Some(CIInd cvN _)=>matchesPin cvN(toConstantVal nonemptyA)|_=>false end))
 (G.test nonemptyIntroName(fun found=>match found with Some(CICtor cvNi 1 1)=>matchesPin cvNi(toConstantVal nonemptyIntroA)|_=>false end)))
 (G.test nonemptyRecName(fun found=>match found with Some(CIRec cvNr 3 3 _)=>matchesPin cvNr(toConstantVal nonemptyRecA)|_=>false end)))
 (Q.ret bool(matchesPin cv choiceA))else Q.ret bool false.
Definition trustCompiler cv:=G.andThen(G.andThen
 (G.test trueName(fun found=>match found with Some(CIInd cvT _)=>matchesPin cvT trueCvA|_=>false end))
 (G.test trueIntroName(fun found=>match found with Some(CICtor cvTi 0 0)=>matchesPin cvTi trueIntroCvA|_=>false end)))
 (Q.ret bool(matchesPin cv trustCompilerA)).
Definition reduceStored c:=G.test c(fun found=>match found with Some(CIAxiom cvR)=>matchesPin cvR(reduceOpCvA c)|_=>false end).
Definition reduceElem c:=if Name_eqb c reduceNatName then
 G.test natName(fun found=>match found with Some ci=>ci_eqb ci B.natRaw|None=>false end)
 else G.test boolName(fun found=>match found with Some(CIInd cvB _)=>matchesPin cvB boolCvA|_=>false end).
Definition ofReduce cv:=let c:=ofReduceOp(cv_name cv)in
 G.andThen(G.andThen(G.andThen eqPresent(reduceElem c))(reduceStored c))(Q.ret bool(matchesPin cv(ofReducePinA(cv_name cv)))).
Definition reduceGuard c:=G.andThen(Q.ret bool(looseBVarsBounded 0(reduceDeclPin c)&&negb(hasFvar(reduceDeclPin c))&&allLevelParamsDefined nil(reduceDeclPin c)))
 (G.resolution(reduceDeclPin c)).
Theorem eq_exact fe:Q.interpret bool eqPresent(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.eqPresent fe.
Proof. reflexivity. Qed.
Theorem standard_exact fe cv:Q.interpret bool(standard cv)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.standard fe cv.
Proof.
 unfold standard,D.standard;destruct(Name_eqb(cv_name cv)propextName);[rewrite !G.and_exact,eq_exact;reflexivity|].
 destruct(Name_eqb(cv_name cv)choiceName);[rewrite !G.and_exact|];reflexivity.
Qed.
Theorem trust_exact fe cv:Q.interpret bool(trustCompiler cv)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.trustCompiler fe cv.
Proof. unfold trustCompiler,D.trustCompiler;rewrite !G.and_exact;reflexivity. Qed.
Theorem stored_exact fe c:Q.interpret bool(reduceStored c)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.reduceStored fe c.
Proof. reflexivity. Qed.
Theorem elem_exact fe c:Q.interpret bool(reduceElem c)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.reduceElem fe c.
Proof. unfold reduceElem,D.reduceElem;destruct(Name_eqb c reduceNatName);reflexivity. Qed.
Theorem of_reduce_exact fe cv:Q.interpret bool(ofReduce cv)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.ofReduce fe cv.
Proof. unfold ofReduce,D.ofReduce;rewrite !G.and_exact,eq_exact,elem_exact,stored_exact;reflexivity. Qed.
Theorem guard_exact fe c:Q.interpret bool(reduceGuard c)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.reduceGuard fe c.
Proof. unfold reduceGuard,D.reduceGuard;rewrite G.and_exact,G.resolution_exact;reflexivity. Qed.
End SourcePromiseAxiomQueries.
Print Assumptions SourcePromiseAxiomQueries.standard_exact.
Print Assumptions SourcePromiseAxiomQueries.of_reduce_exact.
