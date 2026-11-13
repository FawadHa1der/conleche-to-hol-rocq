(** Actual well-denoted source constructor spines supply the universe
    arity and all function slots needed by the constructed stored runtime
    companion. The recovered payload is exactly the source argument tail. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  OpenTyping SourceSpines SpineModel SourceProjectionTypes StoredLfpDatum StoredConstructorRuntime.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStoredConstructorShape.
Section Shape.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(datum:StoredLfpDatum.Data V)(env:Env)(cval:Name->(Name->nat)->V).
Hypothesis runtime:StoredConstructorRuntime.Holds C M H datum env cval.
Theorem positive:forall c j cv np nf,
  c<StoredLfpDatum.members datum->j<StoredLfpDatum.constructorCount datum c->
  Env_find env(StoredLfpDatum.constructorName datum c j)=Some(CICtor cv np nf)->
  forall theta rho d e us psi frame index,
  getAppFn e=EConst(StoredLfpDatum.constructorName datum c j)us->length(getAppArgs e)=np+nf->
  WellDenoted cval env theta rho(OpenTyping.readAt d e)->
  StoredLfpDatum.level datum psi<>0->StoredLfpDatum.ParameterSat C M H datum psi frame->
  P.mem C index(StoredLfpDatum.indices C M H datum psi frame c)->
  P.mem C(interp cval env theta rho(OpenTyping.readAt d e))
    (P.app C M(StoredLfpDatum.carrier C M H datum psi frame c)index)->
  interp cval env theta rho(OpenTyping.readAt d e)=StoredLfpDatum.injection datum psi c j
    (skipn np(map(fun a=>interp cval env theta rho(OpenTyping.readAt d a))(getAppArgs e))).
Proof.
  intros c j cv np nf member selected found theta rho d e us psi frame index head count denoted
    positive satisfied indexMember valueMember.
  pose(values:=map(fun a=>interp cval env theta rho(OpenTyping.readAt d a))(getAppArgs e)).
  assert(size:length values=np+nf)by(unfold values;rewrite length_map;exact count).
  assert(reading:interp cval env theta rho(OpenTyping.readAt d e)=
    SpineModel.apps(SourceProjectionTypes.head cval env theta(StoredLfpDatum.constructorName datum c j)us)values).
  { rewrite <-(mkAppN_getApp e)at 1;rewrite SourceSpines.reading,head.
    change(OpenTyping.readAt d(EConst(StoredLfpDatum.constructorName datum c j)us))with
      (EConst(StoredLfpDatum.constructorName datum c j)us).
    rewrite SpineModel.interp_apps,SourceProjectionTypes.head_rho,map_map;reflexivity. }
  rewrite <-(mkAppN_getApp e),SourceSpines.reading,head in denoted.
  change(OpenTyping.readAt d(EConst(StoredLfpDatum.constructorName datum c j)us))with
    (EConst(StoredLfpDatum.constructorName datum c j)us)in denoted.
  destruct(SpineModel.wellDenoted_spine_inv _ _ _ _ _ _ denoted)as[headRead[args slots]].
  destruct headRead as[ci[lookup arity]];rewrite found in lookup;inversion lookup;subst ci.
  change(length us=length(cv_lparams cv))in arity.
  rewrite SourceProjectionTypes.head_rho,map_map in slots;fold values in slots.
  rewrite reading in valueMember|-*;fold values.
  rewrite <-(firstn_skipn np values)in slots,valueMember.
  rewrite <-(firstn_skipn np values)at 1.
  apply(StoredConstructorRuntime.selected C M H datum env cval runtime c j cv np nf member selected found
    theta us(firstn np values)(skipn np values)psi frame index arity).
  - rewrite length_firstn,size;lia.
  - rewrite length_skipn,size;lia.
  - exact slots.
  - exact positive.
  - exact satisfied.
  - exact indexMember.
  - exact valueMember.
Qed.
End Shape.
End SourceStoredConstructorShape.
Print Assumptions SourceStoredConstructorShape.positive.
