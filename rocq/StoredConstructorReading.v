(** The LfpCtorReads companion of a recorded block. Its canonical raw
    constructor telescope and the retained normal fields agree domain by
    domain at the satisfied parameter/hole context. Installations must
    construct this record; it is not a primitive or an acceptance premise.
    Readings remain in the datum's frozen environment, whose extension to
    the current model is retained by StoredFormerSyntax. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping FormerCheckFacts StoredLfpDatum
  NormalTeleAcc SpecializedTelescopeDomains ResolvedReading.
Import ListNotations.
Unset Implicit Arguments.
Module StoredConstructorReading.
Import BlockInstallation BlockPositivity OpenTyping.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable datum:StoredLfpDatum.Data V.
Local Abbreviation frozen:=(StoredLfpDatum.frozenEnv datum).
Local Abbreviation values:=(StoredLfpDatum.frozenValues datum).
Definition HoleTypes(env:Env)(np:nat)(types:list Expr):Prop:=
  length types=StoredLfpDatum.members datum /\
  forall m,m<StoredLfpDatum.members datum->exists cv caps ty,
    Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps) /\
    instPisWith(nestPhs np)(cv_type cv)=Some ty /\readAt(np+m)ty=nth m types(ESort LZero).
Definition Parameters(cv:ConstantVal)(np:nat):Prop:=forall psi rho,
  StoredLfpDatum.ParameterSat C M H datum psi rho->
  Sat values frozen psi(rev(FormerCheckFacts.parameters np cv))rho.
Definition Canonical(env:Env)(c j:nat)(cv:ConstantVal)(np nf:nat):Prop:=
  exists crest,nestCanonCrest(StoredLfpDatum.names datum)(map LParam(cv_lparams cv))np(cv_type cv)=Some crest /\
    nestOcc(StoredLfpDatum.names datum)0 0 crest=false /\
    forall psi,length(StoredLfpDatum.params datum psi)=np /\
      length(StoredLfpDatum.fields datum psi c j)=nf /\
      exists fields types,
        readAt(np+StoredLfpDatum.members datum)crest=
          InductiveBlocks.mkPis fields(mkAppN(EBVar(nf+(StoredLfpDatum.members datum-1-c)))
            (StoredLfpDatum.resultIndices datum psi c j)) /\
        length fields=nf /\HoleTypes env np types /\
        NormalTelescopeAccessibility.FieldsEqOn C M H values frozen psi
          (fun rho rho'=>Sat values frozen psi(rev(StoredLfpDatum.params datum psi++types))rho /\
            Sat values frozen psi(rev(StoredLfpDatum.params datum psi++types))rho')
          fields(StoredLfpDatum.fields datum psi c j).
Record Entry(env:Env)(c j:nat)(cv:ConstantVal)(np nf:nat):Prop:={
  lookup:Env_find env(StoredLfpDatum.constructorName datum c j)=Some(CICtor cv np nf);
  closed:hasFvar(cv_type cv)=false;
  bounded:looseBVarsBounded 0(cv_type cv)=true;
  declared:allLevelParamsDefined(cv_lparams cv)(cv_type cv)=true;
  supported:constsResolve env(cv_type cv)=true;
  common_levels:forall m,m<StoredLfpDatum.members datum->exists cvm caps,
    Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cvm caps) /\cv_lparams cvm=cv_lparams cv;
  parameters:Parameters cv np;
  canonical:Canonical env c j cv np nf;
  canonical_resolved:forall crest,
    nestCanonCrest(StoredLfpDatum.names datum)(map LParam(cv_lparams cv))np(cv_type cv)=Some crest->
    constsResolve frozen crest=true
}.
Record Holds(env:Env):Prop:={
  names:length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum;
  constructors:forall c,c<StoredLfpDatum.members datum->forall j,j<StoredLfpDatum.constructorCount datum c->
    exists cv np nf,Entry env c j cv np nf
}.
Lemma hole_types_extension:forall env next,
  (forall n ci,Env_find env n=Some ci->Env_find next n=Some ci)->
  forall np types,HoleTypes env np types->HoleTypes next np types.
Proof.
  intros env next growth np types[len members];split;[exact len|].
  intros m bound;destruct(members m bound)as[cv[caps[ty[found shape]]]].
  exists cv,caps,ty;split;[exact(growth _ _ found)|exact shape].
Qed.
Lemma canonical_extension:forall env next,
  (forall n ci,Env_find env n=Some ci->Env_find next n=Some ci)->
  forall c j cv np nf,Canonical env c j cv np nf->Canonical next c j cv np nf.
Proof.
  intros env next growth c j cv np nf[crest[run[free readings]]].
  exists crest;split;[exact run|split;[exact free|]].
  intro psi;destruct(readings psi)as[params[len[fields[types[equal[count[holes domains]]]]]]].
  split;[exact params|split;[exact len|exists fields,types;split;[exact equal|split;[exact count|split]]]].
  - exact(hole_types_extension env next growth np types holes).
  - exact domains.
Qed.
Theorem entry_extension:forall env next,
  (forall n ci,Env_find env n=Some ci->Env_find next n=Some ci)->
  forall c j cv np nf,Entry env c j cv np nf->Entry next c j cv np nf.
Proof.
  intros env next growth c j cv np nf old;constructor.
  - exact(growth _ _(lookup env c j cv np nf old)).
  - exact(closed env c j cv np nf old).
  - exact(bounded env c j cv np nf old).
  - exact(declared env c j cv np nf old).
  - eapply ResolvedReading.constsResolve_extend;[exact growth|exact(supported env c j cv np nf old)].
  - intros m bound;destruct(common_levels env c j cv np nf old m bound)as[cvm[caps[found equal]]].
    exists cvm,caps;split;[exact(growth _ _ found)|exact equal].
  - exact(parameters env c j cv np nf old).
  - exact(canonical_extension env next growth c j cv np nf(canonical env c j cv np nf old)).
  - exact(canonical_resolved env c j cv np nf old).
Qed.
Theorem extension:forall env next,
  (forall n ci,Env_find env n=Some ci->Env_find next n=Some ci)->Holds env->Holds next.
Proof.
  intros env next growth old;constructor;[exact(names env old)|].
  intros c bound j selected;destruct(constructors env old c bound j selected)as[cv[np[nf entry]]].
  exists cv,np,nf;exact(entry_extension env next growth c j cv np nf entry).
Qed.
End Reading.
End StoredConstructorReading.
Print Assumptions StoredConstructorReading.extension.
