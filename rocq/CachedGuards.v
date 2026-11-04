(** Source StateC environment-index guards and its plain resolution descent.
    Lookup correspondence transports every guard, including dependencies in
    free-variable annotations and the complete literal support lists. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall SourceIndex SourceIndexPrefix
  CoreLiterals MajorPreparation CoreReduction CoreCertificates.
Import ListNotations.
Unset Implicit Arguments.
Module CachedGuards.
Import BlockInstallation.
Definition isCtorAppC fe e:=match getAppFn e with
  |EConst n _=>match SourceIndex.find fe n with Some(CICtor _ _ _)=>true|_=>false end|_=>false end.
Definition headHintC fe e:=match getAppFn e with
  |EConst n _=>match SourceIndex.find fe n with Some(CIDefn _ _ hint)=>hint|_=>HintOpaque end|_=>HintOpaque end.
Definition unfoldableHeadC fe e:=match getAppFn e with
  |EConst n us=>match SourceIndex.find fe n with
    |Some(CIDefn cv _ _)=>Nat.eqb(length us)(length(cv_lparams cv))|_=>false end|_=>false end.
Definition etaCtorShapeC fe e:=match getAppFn e with
  |EConst n _=>match SourceIndex.find fe n with
    |Some(CICtor _ np nf)=>Nat.eqb(length(getAppArgs e))(np+nf)|_=>false end|_=>false end.
Definition sameConstHeadsC a b:=match a,b with
  |EApp f1 _,EApp f2 _=>match getAppFn f1,getAppFn f2 with
    |EConst n1 _,EConst n2 _=>Name_eqb n1 n2|_,_=>false end|_,_=>false end.
Definition rawNatLitC e:=match e with
  |ELit(LitNat n)=>Some n|EConst c[]=>if Name_eqb c natZeroName then Some 0 else None|_=>None end.
Fixpoint constsResolveFP fe e:=match e with
  |EBVar _|ESort _=>true
  |EConst n _=>isSome(SourceIndex.find fe n)
  |EFVar _ ty=>constsResolveFP fe ty
  |EApp a b|ELam a b|EForall a b=>constsResolveFP fe a &&constsResolveFP fe b
  |ELet ty v b=>constsResolveFP fe ty &&constsResolveFP fe v &&constsResolveFP fe b
  |EProj n _ e=>isSome(SourceIndex.find fe n)&&constsResolveFP fe e
  |ELit(LitNat _)=>forallb(fun n=>isSome(SourceIndex.find fe n))[natName;natZeroName;natSuccName]
  |ELit(LitStr _)=>forallb(fun n=>isSome(SourceIndex.find fe n))InductiveBlocks.litGuardNames end.
Theorem heads_correspond:forall fe env,(forall n,SourceIndex.find fe n=Env_find env n) ->forall e,
  isCtorAppC fe e=MajorPreparation.isCtorApp env e /\headHintC fe e=CoreReduction.headHint env e /\
  unfoldableHeadC fe e=CoreReduction.unfoldableHead env e /\etaCtorShapeC fe e=CoreCertificates.etaCtorShape env e.
Proof.
  intros fe env he e;unfold isCtorAppC,MajorPreparation.isCtorApp,headHintC,CoreReduction.headHint,
    unfoldableHeadC,CoreReduction.unfoldableHead,etaCtorShapeC,CoreCertificates.etaCtorShape.
  destruct(getAppFn e);try(repeat split;reflexivity);rewrite he;repeat split;reflexivity.
Qed.
Lemma resolved_list:forall fe env,(forall n,SourceIndex.find fe n=Env_find env n) ->forall ns,
  forallb(fun n=>isSome(SourceIndex.find fe n))ns=forallb(resolved env)ns.
Proof. intros fe env he ns;induction ns;cbn[forallb];[reflexivity|unfold resolved;rewrite he,IHns;reflexivity]. Qed.
Theorem resolution_corresponds:forall fe env,(forall n,SourceIndex.find fe n=Env_find env n) ->forall e,
  constsResolveFP fe e=constsResolve env e.
Proof.
  intros fe env he e;induction e;cbn[constsResolveFP constsResolve resolved];try reflexivity;
    try(rewrite he;reflexivity);try congruence.
  - destruct l;apply resolved_list;exact he.
  - rewrite he,IHe;reflexivity.
Qed.
Theorem heads_prefix:forall env k,NoDup(map ci_name(env_consts env)) ->forall e,
  isCtorAppC(SourceIndex.restrictTo(SourceIndex.make env)k)e=MajorPreparation.isCtorApp(SourceIndexPrefix.prefix env k)e /\
  headHintC(SourceIndex.restrictTo(SourceIndex.make env)k)e=CoreReduction.headHint(SourceIndexPrefix.prefix env k)e /\
  unfoldableHeadC(SourceIndex.restrictTo(SourceIndex.make env)k)e=CoreReduction.unfoldableHead(SourceIndexPrefix.prefix env k)e /\
  etaCtorShapeC(SourceIndex.restrictTo(SourceIndex.make env)k)e=CoreCertificates.etaCtorShape(SourceIndexPrefix.prefix env k)e.
Proof. intros;apply heads_correspond;apply SourceIndexPrefix.find_prefix;assumption. Qed.
Theorem resolution_prefix:forall env k,NoDup(map ci_name(env_consts env)) ->forall e,
  constsResolveFP(SourceIndex.restrictTo(SourceIndex.make env)k)e=constsResolve(SourceIndexPrefix.prefix env k)e.
Proof. intros;apply resolution_corresponds;apply SourceIndexPrefix.find_prefix;assumption. Qed.
Lemma same_heads:forall a b,sameConstHeadsC a b=CoreReduction.sameConstHeads a b.
Proof. reflexivity. Qed.
Lemma raw_nat:forall e,rawNatLitC e=CoreLiterals.rawNatLit e.
Proof. reflexivity. Qed.
End CachedGuards.
Print Assumptions CachedGuards.heads_prefix.
Print Assumptions CachedGuards.resolution_prefix.
