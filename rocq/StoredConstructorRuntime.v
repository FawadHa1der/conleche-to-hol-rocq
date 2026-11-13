(** Runtime constructor shape is retained alongside each constructed
    stored presentation. It concerns actual saturated, slotted named
    applications, including applications at a different universe instance
    from the target carrier. Installations must construct this companion. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  SpineModel StoredLfpDatum SourceProjectionTypes SourceModelExtension SourceProjectionInvariant.
Unset Implicit Arguments.
Module StoredConstructorRuntime.
Section Runtime.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition Positive(datum:StoredLfpDatum.Data V)(env:Env)(cval:Name->(Name->nat)->V)
  (c j:nat)(cv:ConstantVal)(np nf:nat):Prop:=
  forall theta us ps fs psi rho index,
    length us=length(cv_lparams cv)->length ps=np->length fs=nf->
    SpineModel.Slots(SourceProjectionTypes.head cval env theta(StoredLfpDatum.constructorName datum c j)us)(ps++fs)->
    StoredLfpDatum.level datum psi<>0->StoredLfpDatum.ParameterSat C M H datum psi rho->
    P.mem C index(StoredLfpDatum.indices C M H datum psi rho c)->
    P.mem C(SpineModel.apps(SourceProjectionTypes.head cval env theta(StoredLfpDatum.constructorName datum c j)us)(ps++fs))
      (P.app C M(StoredLfpDatum.carrier C M H datum psi rho c)index)->
    SpineModel.apps(SourceProjectionTypes.head cval env theta(StoredLfpDatum.constructorName datum c j)us)(ps++fs)=
      StoredLfpDatum.injection datum psi c j fs.
Definition Holds(datum:StoredLfpDatum.Data V)(env:Env)(cval:Name->(Name->nat)->V):Prop:=
  forall c,c<StoredLfpDatum.members datum->forall j,j<StoredLfpDatum.constructorCount datum c->
    exists cv np nf,Env_find env(StoredLfpDatum.constructorName datum c j)=Some(CICtor cv np nf) /\
      Positive datum env cval c j cv np nf.
Theorem extension:forall datum env cval next nextval,
  SourceModelExtension.Holds env cval next nextval->Holds datum env cval->Holds datum next nextval.
Proof.
  intros datum env cval next nextval growth old c member j selected.
  destruct(old c member j selected)as[cv[np[nf[lookup shape]]]].
  exists cv,np,nf;split;[exact(SourceModelExtension.lookup _ _ _ _ growth _ _ lookup)|].
  intros theta us ps fs psi rho index arity params fields slots positive satisfied indexMember value.
  rewrite(SourceProjectionInvariant.head _ _ _ _ growth _ _ lookup)in slots,value|-*.
  exact(shape theta us ps fs psi rho index arity params fields slots positive satisfied indexMember value).
Qed.
Theorem selected:forall datum env cval,Holds datum env cval->forall c j cv np nf,
  c<StoredLfpDatum.members datum->j<StoredLfpDatum.constructorCount datum c->
  Env_find env(StoredLfpDatum.constructorName datum c j)=Some(CICtor cv np nf)->
  Positive datum env cval c j cv np nf.
Proof.
  intros datum env cval holds c j cv np nf member chosen lookup.
  destruct(holds c member j chosen)as[actual[np0[nf0[found law]]]].
  rewrite lookup in found;inversion found;subst;exact law.
Qed.
Definition Coverage(env:Env)(cval:Name->(Name->nat)->V)(blocks:list(StoredLfpDatum.Data V)):Prop:=
  forall datum,In datum blocks->Holds datum env cval.
Theorem coverage_empty:forall env cval,Coverage env cval nil.
Proof. intros env cval datum impossible;contradiction. Qed.
Theorem coverage_append:forall env cval left right,
  Coverage env cval left->Coverage env cval right->Coverage env cval(left++right).
Proof. intros env cval left right hl hr datum member;apply in_app_iff in member as[member|member];auto. Qed.
Theorem coverage_extension:forall env cval next nextval blocks,
  SourceModelExtension.Holds env cval next nextval->Coverage env cval blocks->Coverage next nextval blocks.
Proof. intros env cval next nextval blocks growth old datum member;exact(extension datum env cval next nextval growth(old datum member)). Qed.
End Runtime.
End StoredConstructorRuntime.
Print Assumptions StoredConstructorRuntime.extension.
