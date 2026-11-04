(** All declaration-side lookup and literal guards use the fixed FEnv
    index, including deferred prefix views. Pure guard lifts preserve CState;
    inference and comparison share the actual memoized executable state. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockParts BlockInstall LevelCompare SourceIndex SourceCheckerSplit
  CachedState CachedGuards CachedIndexedInference CachedExecutable CachedDeclarationChecks CachedCheckedValues.
Import ListNotations.
Unset Implicit Arguments.
Module CachedIndexedValues.
Import BlockInstallation CachedState CachedDeclarationChecks.
Definition unresolved fe e:=
  if (negb(CachedIndexedInference.strLitSupportedF fe)&&CoreLiteralGuards.CoreLiteralGuards.hasStrLit e)||
    InductiveBlocks.mentionsAnyConst[sorryAxName]e then Unsupported else Invalid.
Definition header fe cv:Result unit:=
  guard(negb(isSome(SourceIndex.find fe(cv_name cv))))Invalid DuplicateName;;
  guard(negb(Name_mem(cv_name cv)reservedBasisNames))Invalid ReservedName;;
  guard(Name_nodup(cv_lparams cv))Invalid DuplicateLevels;;
  guard(looseBVarsBounded 0(cv_type cv))Invalid LooseVariable;;
  guard(negb(hasFvar(cv_type cv)))Invalid FreeVariable;;
  guard(allLevelParamsDefined(cv_lparams cv)(cv_type cv))Invalid UndeclaredLevel;;
  guard(CachedGuards.constsResolveFP fe(cv_type cv))(unresolved fe(cv_type cv))UnresolvedConstant.
Definition valueGuards fe cv val:Result unit:=
  guard(looseBVarsBounded 0 val)Invalid LooseVariable;;
  guard(negb(hasFvar val))Invalid FreeVariable;;
  guard(allLevelParamsDefined(cv_lparams cv)val)Invalid UndeclaredLevel;;
  guard(CachedGuards.constsResolveFP fe val)(unresolved fe val)UnresolvedConstant.
Definition theoremGuards fe cv val u:Result unit:=
  ok<-liftFueled UniverseMismatch(UniverseCompare.isEquiv u LZero);;
  guard ok Invalid UniverseMismatch;;valueGuards fe cv val.
Definition constant r fe cv:CheckCM unit:=bindC(lift(header fe cv))(fun _=>bindC(typeI r cv)(fun _=>retC tt)).
Definition value r fe cv val:CheckCM unit:=bindC(lift(valueGuards fe cv val))(fun _=>valueI r cv val).
Definition check r fe cv val:CheckCM unit:=bindC(constant r fe cv)(fun _=>value r fe cv val).
Definition group r fe(g:SourceCheckerSplit.ValueGroup):CheckCM unit:=
  bindC(typeI r(SourceCheckerSplit.header g))(fun u=>
  bindC(lift(match SourceCheckerSplit.kind g with
    |SourceCheckerSplit.TheoremValue=>theoremGuards fe(SourceCheckerSplit.header g)(SourceCheckerSplit.value g)u
    |_=>ret tt end))(fun _=>valueI r(SourceCheckerSplit.header g)(SourceCheckerSplit.value g))).
Definition run mode fe cv val:=check(CachedExecutable.core mode fe)fe cv val empty.
Definition runGroup mode fe g:=group(CachedExecutable.core mode fe)fe g empty.
Section Correspondence.
Variables(fe:SourceIndex.Indexed)(env:Env).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Lemma error_reference:forall e,unresolved fe e=unresolvedConstsKind env e.
Proof. intro e;unfold unresolved,unresolvedConstsKind;rewrite(proj2(CachedIndexedInference.literals fe env lookup));reflexivity. Qed.
Theorem header_reference:forall cv,header fe cv=SourceCheckerSplit.installHeader env cv.
Proof.
  intro cv;unfold header,SourceCheckerSplit.installHeader;rewrite lookup,error_reference,
    (CachedGuards.resolution_corresponds fe env lookup);reflexivity.
Qed.
Theorem guards_reference:forall cv val,valueGuards fe cv val=SourceCheckerSplit.installValueGuards env cv val.
Proof.
  intros;unfold valueGuards,SourceCheckerSplit.installValueGuards;rewrite error_reference,
    (CachedGuards.resolution_corresponds fe env lookup);reflexivity.
Qed.
Lemma theorem_reference:forall cv val u,theoremGuards fe cv val u=SourceCheckerSplit.theoremGuards env cv val u.
Proof.
  intros;unfold theoremGuards,SourceCheckerSplit.theoremGuards;rewrite guards_reference;reflexivity.
Qed.
Theorem check_reference:forall r cv val,check r fe cv val=CachedCheckedValues.check r env cv val.
Proof.
  intros;unfold check,constant,value,CachedCheckedValues.check,constantI,checkedValueI;rewrite header_reference,guards_reference;reflexivity.
Qed.
Theorem group_reference:forall r g,group r fe g=groupI r env g.
Proof.
  intros;unfold group,groupI;destruct(SourceCheckerSplit.kind g);try reflexivity.
  unfold theoremGuards,SourceCheckerSplit.theoremGuards;rewrite guards_reference;reflexivity.
Qed.
End Correspondence.
End CachedIndexedValues.
Print Assumptions CachedIndexedValues.check_reference.
Print Assumptions CachedIndexedValues.group_reference.
