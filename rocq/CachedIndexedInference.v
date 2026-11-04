(** Indexed literal guards and the actual cached projection inference
    operation. Failure categories follow the source's separate guards,
    including indexed-structure decline versus malformed-projection reject.
    Error display strings remain represented by the shared error sites. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreLiterals CoreInference
  MajorPreparation CachedBulk CachedLevelSubstitution.
Import ListNotations.
Unset Implicit Arguments.
Module CachedIndexedInference.
Import BlockInstallation CoreLiterals.
Definition natLitSupportedF fe:=natIndOk(SourceIndex.find fe natName)&&
  natZeroOk(SourceIndex.find fe natZeroName)&&natSuccOk(SourceIndex.find fe natSuccName).
Definition strLitSupportedF fe:=natLitSupportedF fe&&stringTyOk(SourceIndex.find fe stringName)&&
  stringOfListTyOk(SourceIndex.find fe stringOfListName)&&listTyOk(SourceIndex.find fe listName)&&
  listNilTyOk(SourceIndex.find fe listNilName)&&listConsTyOk(SourceIndex.find fe listConsName)&&
  charTyOk(SourceIndex.find fe charName)&&charOfNatTyOk(SourceIndex.find fe charOfNatName).
Theorem literals:forall fe env,(forall n,SourceIndex.find fe n=Env_find env n) ->
  natLitSupportedF fe=natLitSupported env /\strLitSupportedF fe=strLitSupported env.
Proof.
  intros;unfold strLitSupportedF,natLitSupportedF,natLitSupported,strLitSupported,
    CoreLiteralGuards.CoreLiteralGuards.natLitSupported;rewrite !H;split;reflexivity.
Qed.
Definition indexedStructLike(find:Name->option ConstantInfo)T sn i nArgs:=
  Name_eqb T sn&&match find T with
  |Some(CIInd _ caps)=>match caps_ctors caps with
    |[c]=>Nat.ltb(caps_nparams caps)nArgs&&match find c with
      |Some(CICtor _ _ nF)=>Nat.ltb i nF|_=>false end
    |_=>false end|_=>false end.
Definition projectionMiss{A}find(hasTable:bool)T sn i nArgs:Result A:=
  if hasTable then fail Invalid FieldIndex else
  if indexedStructLike find T sn i nArgs then fail Unsupported ContainerIndex
  else fail Invalid MissingContainer.
Definition typeAtI entry us targs pe:=CachedBulk.instantiateListC
  (CachedLevelSubstitution.instLevelParamsP(pe_levelParams entry)us(pe_body entry))(pe::rev targs)0.
Theorem typeAt_corresponds:forall entry us targs pe,typeAtI entry us targs pe=CoreInference.typeAt entry us targs pe.
Proof. intros;unfold typeAtI,CoreInference.typeAt;rewrite CachedBulk.instantiateList_correct,CachedLevelSubstitution.substitution_correct;reflexivity. Qed.
Definition projection fe sn i pe te:Result Expr:=match getAppFn te with
  |EConst T us=>match SourceIndex.findProj fe T i with
    |Some entry=>
      guard(Name_eqb T sn)Invalid MissingContainer;;
      guard(Nat.eqb(length(getAppArgs te))(pe_numParams entry))Invalid ParameterMismatch;;
      if Nat.eqb(length us)(length(pe_levelParams entry))then
        guard(MajorPreparation.entryFireOk entry us)Invalid LargePropElimination;;
        ret(typeAtI entry us(getAppArgs te)pe)
      else fail Unsupported ContainerLevels
    |None=>projectionMiss(SourceIndex.find fe)(isSome(SourceIndex.findTable fe T))T sn i(length(getAppArgs te))end
  |_=>fail Invalid MissingContainer end.
Theorem projection_success:forall fe env,
  (forall n i,SourceIndex.findProj fe n i=Env_findProj env n i) ->
  forall sn i pe te v,projection fe sn i pe te=ret v <->CoreInference.inferProjection env sn i pe te=ret v.
Proof.
  intros fe env hp sn i pe te v;unfold projection,CoreInference.inferProjection.
  destruct(getAppFn te);try(split;discriminate).
  rewrite hp;destruct(Env_findProj env n i)as[entry|].
  - destruct(Name_eqb n sn);cbn[guard bind ret andb];try(split;discriminate).
    destruct(Nat.eqb(length(getAppArgs te))(pe_numParams entry));cbn[guard bind ret andb];try(split;discriminate).
    destruct(Nat.eqb(length l)(length(pe_levelParams entry)));cbn[guard bind ret andb];try(split;discriminate).
    destruct(MajorPreparation.entryFireOk entry l);cbn[guard bind ret];try(split;discriminate).
    rewrite typeAt_corresponds;reflexivity.
  - unfold projectionMiss;destruct(isSome(SourceIndex.findTable fe n));[split;discriminate|].
    destruct(indexedStructLike(SourceIndex.find fe)n sn i(length(getAppArgs te)));split;discriminate.
Qed.
Theorem existing_table_rejects_bad_index:forall A find T sn i nArgs,
  @projectionMiss A find true T sn i nArgs=fail Invalid FieldIndex.
Proof. reflexivity. Qed.
Theorem indexed_structure_declines:forall A find T sn i nArgs,
  indexedStructLike find T sn i nArgs=true ->
  @projectionMiss A find false T sn i nArgs=fail Unsupported ContainerIndex.
Proof. intros;unfold projectionMiss;rewrite H;reflexivity. Qed.
End CachedIndexedInference.
Print Assumptions CachedIndexedInference.projection_success.
