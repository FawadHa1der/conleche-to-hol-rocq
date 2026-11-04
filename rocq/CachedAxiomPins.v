(** The standard and compiler-trust axiom pins on the fixed source index.
    Every environment-dependent test uses find on that index, including
    restricted prefix views and read-only overlays. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SyntaxEquality BasisSyntax SourceAxiomPins SourceTrustStage
  CoreNative SourceIndex CachedGuards.
Unset Implicit Arguments.
Module CachedAxiomPins.
Import SourceAxiomPins SourceTrustStage CoreNative.
Module B:=BasisSyntax.
Definition eqPresent fe:=match SourceIndex.find fe eqName with Some ci=>ci_eqb ci B.eqRaw|None=>false end.
Definition standard fe cv:=if Name_eqb(cv_name cv)propextName then
  eqPresent fe &&
  (match SourceIndex.find fe iffName with Some(CIInd cvI _)=>matchesPin cvI(toConstantVal iffA)|_=>false end) &&
  (match SourceIndex.find fe iffIntroName with Some(CICtor cvIi 2 2)=>matchesPin cvIi(toConstantVal iffIntroA)|_=>false end) &&
  (match SourceIndex.find fe iffRecName with Some(CIRec cvIr 4 4 _)=>matchesPin cvIr(toConstantVal iffRecA)|_=>false end) &&
  matchesPin cv propextA
  else if Name_eqb(cv_name cv)choiceName then
  (match SourceIndex.find fe nonemptyName with Some(CIInd cvN _)=>matchesPin cvN(toConstantVal nonemptyA)|_=>false end) &&
  (match SourceIndex.find fe nonemptyIntroName with Some(CICtor cvNi 1 1)=>matchesPin cvNi(toConstantVal nonemptyIntroA)|_=>false end) &&
  (match SourceIndex.find fe nonemptyRecName with Some(CIRec cvNr 3 3 _)=>matchesPin cvNr(toConstantVal nonemptyRecA)|_=>false end) &&
  matchesPin cv choiceA else false.
Definition trustCompiler fe cv:=
  (match SourceIndex.find fe trueName with Some(CIInd cvT _)=>matchesPin cvT trueCvA|_=>false end) &&
  (match SourceIndex.find fe trueIntroName with Some(CICtor cvTi 0 0)=>matchesPin cvTi trueIntroCvA|_=>false end) &&
  matchesPin cv trustCompilerA.
Definition reduceStored fe c:=match SourceIndex.find fe c with
  |Some(CIAxiom cvR)=>matchesPin cvR(reduceOpCvA c)|_=>false end.
Definition reduceElem fe c:=if Name_eqb c reduceNatName then
  match SourceIndex.find fe natName with Some ci=>ci_eqb ci B.natRaw|None=>false end
  else match SourceIndex.find fe boolName with Some(CIInd cvB _)=>matchesPin cvB boolCvA|_=>false end.
Definition ofReduce fe cv:=let c:=ofReduceOp(cv_name cv)in
  eqPresent fe &&reduceElem fe c &&reduceStored fe c &&matchesPin cv(ofReducePinA(cv_name cv)).
Definition reduceGuard fe c:=looseBVarsBounded 0(reduceDeclPin c) &&negb(hasFvar(reduceDeclPin c)) &&
  allLevelParamsDefined nil(reduceDeclPin c) &&CachedGuards.constsResolveFP fe(reduceDeclPin c).
Section Correspondence.
Variables(fe:SourceIndex.Indexed)(env:Env).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Theorem eq_reference:eqPresent fe=SourceAxiomPins.eqPresent env.
Proof. unfold eqPresent,SourceAxiomPins.eqPresent;rewrite lookup;reflexivity. Qed.
Theorem standard_reference:forall cv,standard fe cv=SourceAxiomPins.stdAxiomOk env cv.
Proof. intro;unfold standard,SourceAxiomPins.stdAxiomOk;rewrite eq_reference;repeat rewrite lookup;reflexivity. Qed.
Theorem trust_reference:forall cv,trustCompiler fe cv=SourceTrustStage.trustCompilerOk env cv.
Proof. intro;unfold trustCompiler,SourceTrustStage.trustCompilerOk;repeat rewrite lookup;reflexivity. Qed.
Theorem stored_reference:forall c,reduceStored fe c=SourceTrustStage.reduceStoredOk env c.
Proof. intro;unfold reduceStored,SourceTrustStage.reduceStoredOk;rewrite lookup;reflexivity. Qed.
Theorem elem_reference:forall c,reduceElem fe c=SourceTrustStage.reduceElemOk env c.
Proof. intro;unfold reduceElem,SourceTrustStage.reduceElemOk;repeat rewrite lookup;reflexivity. Qed.
Theorem ofReduce_reference:forall cv,ofReduce fe cv=SourceTrustStage.ofReduceAxOk env cv.
Proof. intro;unfold ofReduce,SourceTrustStage.ofReduceAxOk;rewrite eq_reference,elem_reference,stored_reference;reflexivity. Qed.
Theorem guard_reference:forall c,reduceGuard fe c=SourceTrustStage.reducePinGuard env c.
Proof.
  intro;unfold reduceGuard,SourceTrustStage.reducePinGuard;
    rewrite(CachedGuards.resolution_corresponds fe env lookup);reflexivity.
Qed.
End Correspondence.
End CachedAxiomPins.
Print Assumptions CachedAxiomPins.standard_reference.
Print Assumptions CachedAxiomPins.ofReduce_reference.
