(** Indexed native-operation install guards. These inspect the post-install
    overlay while recurrence/certificate queries run in the old index. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall CoreLiterals CoreNative NatOperationChecks SourceIndex
  CachedIndexedInference.
Import ListNotations.
Unset Implicit Arguments.
Module CachedNatPins.
Import CoreLiterals CoreNative NatOperationChecks.
Definition guard fe c:=CachedIndexedInference.natLitSupportedF fe &&
  forallb(fun n=>match SourceIndex.find fe n with
    |Some(CIDefn cv _ _)=>match cv_lparams cv with []=>true|_=>false end|_=>false end)(natOpDeps c) &&
  (if Name_eqb c natBeqName ||Name_eqb c natBleName ||Name_mem c natDivModNames then
    monoConstType(SourceIndex.find fe boolTrueName)(EConst boolName[]) &&
    monoConstType(SourceIndex.find fe boolFalseName)(EConst boolName[])else true).
Definition cod fe c e:=if Name_eqb c natBeqName ||Name_eqb c natBleName then
  eqExpr e(EConst boolName[]) &&monoConstType(SourceIndex.find fe boolName)(ESort(LSucc LZero))
  else eqExpr e(EConst natName[]).
Definition pinned fe c ty:=if Name_eqb c natPredName then
  match ty with EForall dom body=>eqExpr dom(EConst natName[]) &&cod fe c body|_=>false end
  else match ty with EForall dom(EForall dom2 body)=>
    eqExpr dom(EConst natName[]) &&eqExpr dom2(EConst natName[]) &&cod fe c body|_=>false end.
Definition stored fe n:=match SourceIndex.find fe n with
  |Some(CIDefn cv _ _)=>(match cv_lparams cv with []=>true|_=>false end) &&pinned fe n(cv_type cv)
  |_=>false end.
Section Correspondence.
Variables(fe:SourceIndex.Indexed)(env:Env).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Theorem guard_reference:forall c,guard fe c=natOpGuard env c.
Proof.
  intro c;unfold guard,natOpGuard;rewrite(proj1(CachedIndexedInference.literals fe env lookup));repeat rewrite lookup.
  assert(he:forall ns,forallb(fun n=>match SourceIndex.find fe n with
    |Some(CIDefn cv _ _)=>match cv_lparams cv with []=>true|_=>false end|_=>false end)ns=
    forallb(fun n=>match Env_find env n with
    |Some(CIDefn cv _ _)=>match cv_lparams cv with []=>true|_=>false end|_=>false end)ns).
  { intro ns;induction ns as[|n ns ih];[reflexivity|cbn[forallb];rewrite lookup,ih;reflexivity]. }
  rewrite he;reflexivity.
Qed.
Theorem cod_reference:forall c e,cod fe c e=natOpCod env c e.
Proof. intros;unfold cod,natOpCod;rewrite lookup;reflexivity. Qed.
Theorem pinned_reference:forall c ty,pinned fe c ty=natOpTyPinned env c ty.
Proof.
  intros;unfold pinned,natOpTyPinned;destruct(Name_eqb c natPredName);destruct ty;try reflexivity.
  - rewrite cod_reference;reflexivity.
  - destruct ty2;try reflexivity;rewrite cod_reference;reflexivity.
Qed.
Theorem stored_reference:forall c,stored fe c=natOpStoredOk env c.
Proof.
  intro c;unfold stored,natOpStoredOk;rewrite lookup;destruct(Env_find env c)as[ci|];[destruct ci|];try reflexivity.
  rewrite pinned_reference;reflexivity.
Qed.
Theorem dependencies_reference:forall ns,forallb(stored fe)ns=forallb(natOpStoredOk env)ns.
Proof. induction ns;[reflexivity|cbn[forallb];rewrite stored_reference,IHns;reflexivity]. Qed.
End Correspondence.
End CachedNatPins.
Print Assumptions CachedNatPins.guard_reference.
Print Assumptions CachedNatPins.dependencies_reference.
