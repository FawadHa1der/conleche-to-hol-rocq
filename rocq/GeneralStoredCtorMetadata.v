(** The actual general-block constructor checks supply the raw metadata
    and common-parameter satisfaction required by its recorded reading.
    The canonical field-reading clause is assembled separately. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FormerCheckFacts
  GeneralBlockConstruction GeneralBlockReadings GeneralStoredDatum GeneralStoredMetadata
  GeneralStoredConstructorValue GeneralStoredConstructorParams GeneralStoredParameters
  SourceInstalledInvariant SourceDeclaration SourceClaims CtorCheckFacts ConstructorGroupFacts
  StoredLfpDatum StoredConstructorReading SatisfiedSpine FittedContext.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredCtorMetadata.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Metadata.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops raw q out.
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops raw q out result).
Local Abbreviation first:=(GeneralBlockConstruction.first C M H env old ops raw q out result).
Local Abbreviation datum:=(GeneralStoredDatum.datum C M H env old mode fuel raw q out result).
Local Abbreviation cv:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl raw=ret out.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Lemma parameters:forall m cs,m<StoredLfpDatum.members datum->nth_error(passCtors q)m=Some cs->
  forall j ctor nf,nth_error cs j=Some(ctor,nf)->
    StoredConstructorReading.Parameters C M H datum ctor(ctxNumParams ctx).
Proof.
  intros m cs bound row j ctor nf selected psi rho sat.
  destruct(GeneralStoredConstructorParams.selected C M H env old mode fuel raw q out result m cs row j ctor nf selected)
    as[sorts checked].
  pose proof(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)as strip.
  pose proof(proj1(proj2(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)))as valid.
  destruct(SatisfiedSpine.telescope cv env1 psi(StoredLfpDatum.params datum psi)rho sat)
    as[values[base[fit[len equal]]]].
  pose proof(TupleExt _ _ equal)as same;rewrite <-same.
  apply(FittedContext.closed cv env1 psi _ _ _ _ strip base values).
  - exact(proj1(SourceDeclaration.closed_type_sound env1 first ops
      (fun ph=>GeneralBlockConstruction.infer_first C M H env old ops raw q out result ph 0)
      (fun ph=>GeneralBlockConstruction.sort_first C M H env old ops raw q out result ph 0)
      ctor valid psi base)).
  - eapply GeneralStoredConstructorParams.fitted with(m:=m)(cs:=cs)(j:=j)(nf:=nf);eassumption.
Qed.
Theorem selected:forall m,m<StoredLfpDatum.members datum->forall j,j<StoredLfpDatum.constructorCount datum m->
  exists ctor nf,
    Env_find out(StoredLfpDatum.constructorName datum m j)=Some(CICtor ctor(ctxNumParams ctx)nf) /\
    hasFvar(cv_type ctor)=false /\looseBVarsBounded 0(cv_type ctor)=true /\
    allLevelParamsDefined(cv_lparams ctor)(cv_type ctor)=true /\
    constsResolve(StoredLfpDatum.frozenEnv datum)(cv_type ctor)=true /\
    (forall member,member<StoredLfpDatum.members datum->exists cvm caps,
      Env_find out(StoredLfpDatum.member datum member)=Some(CIInd cvm caps) /\cv_lparams cvm=cv_lparams ctor) /\
    StoredConstructorReading.Parameters C M H datum ctor(ctxNumParams ctx).
Proof.
  intros m bound j below.
  destruct(GeneralStoredConstructorValue.selected C M H env old mode fuel raw q out result m j below)
    as[cs[ctor[nf[row[item name]]]]].
  destruct(GeneralStoredConstructorParams.selected C M H env old mode fuel raw q out result m cs row j ctor nf item)
    as[sorts checked].
  pose proof(proj1(proj2(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)))as valid.
  destruct(checkConstantVal_inv _ _ _ valid)as[_[_[_[bounded[closed[declared[resolved rest]]]]]]].
  exists ctor,nf;split.
  - rewrite name;eapply GeneralStoredMetadata.constructor_lookup;eassumption.
  - split;[exact closed|split;[exact bounded|split;[exact declared|split;[exact resolved|split]]]].
    + intros member inside.
      exists(nth member(passFormers q)InductiveBlocks.defaultCV),
        (InductiveBlocks.blockCapsAt(passShape q)member(InductiveBlocks.blockRawRec raw));split.
      * eapply GeneralStoredMetadata.member_lookup with(decl:=decl);eassumption.
      * rewrite(GeneralStoredMetadata.member_levels C M H env old mode fuel sourceNp decl raw q out result shape member inside).
        symmetry;eapply GeneralBlockReadings.levels with(sourceNp:=sourceNp)(decl:=decl);try eassumption.
        apply in_concat;exists cs;split;eapply nth_error_In;[exact row|exact item].
    + exact(parameters m cs bound row j ctor nf item).
Qed.
End Metadata.
End GeneralStoredCtorMetadata.
Print Assumptions GeneralStoredCtorMetadata.selected.
