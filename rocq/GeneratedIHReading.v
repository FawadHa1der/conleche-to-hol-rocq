(** Exact generated induction hypotheses: filter enumeration keeps every
    recursive field, and each generated lambda applies the selected actual
    recursor to its prefix, indices, and the field applied to its Pi inputs. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity BlockRecursor OpenSyntaxFacts OpenTyping FlatPosMono
  HoleMono HoleFrame FlatTeleAcc U4Slots FieldInvariants ConstructorReturnTyping CtorReturn BlockParameterValues
  FormerReplacementReading ParameterReading OpenTelescopeReading GeneratedLambdaReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedIHReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono.
Theorem filter_members:forall A D(f:A->option(option D))xs out,
  optionFilterMapM f xs=Some out->forall y,In y out<->exists x,In x xs /\ f x=Some(Some y).
Proof.
  intros A D f xs;induction xs as[|x xs ih];intros out ho y;cbn[optionFilterMapM]in ho.
  - inversion ho;subst;split;[contradiction|intros[z[hz _]];contradiction].
  - destruct(f x)as[[v|]|]eqn:hx;try discriminate;
      destruct(optionFilterMapM f xs)as[ys|]eqn:hys;try discriminate;inversion ho;subst out.
    + simpl;split.
      * intros[->|hy];[exists x;auto|destruct(proj1(ih ys eq_refl y)hy)as[z[hz hf]];exists z;auto].
      * intros[z[[->|hz]hf]];[rewrite hx in hf;inversion hf;auto|right;apply(proj2(ih ys eq_refl y));exists z;auto].
    + split.
      * intro hy;destruct(proj1(ih ys eq_refl y)hy)as[z[hz hf]];exists z;split;[right;exact hz|exact hf].
      * intros[z[[->|hz]hf]];[rewrite hx in hf;discriminate|apply(proj2(ih ys eq_refl y));exists z;auto].
Qed.
Theorem ihGenerate_parts:forall g recOf rlvls x fvs ws pvars rp i ih,
  GeneratedLambdaReading.ihGenerate g recOf rlvls x fvs ws pvars rp i=Some(Some ih)->
  exists t tele vs leaf r,
    nth i(ctorKinds x)FieldOrdinary=FieldRecursive t tele /\
    openPisAtFvars tele(nth i ws defaultExpr)(rp+ctorNumFields x)=Some(vs,leaf) /\ recOf t=Some r /\
    ih=closeLams(map fvarTypeD vs)(rp+ctorNumFields x)
      (mkAppN(EConst r rlvls)(pvars++skipn(majorNumParams(nth t(genClasses g)defaultMajor))(getAppArgs leaf)++[mkAppN(nth i fvs defaultExpr)vs])).
Proof.
  intros g recOf rlvls x fvs ws pvars rp i ih hi;unfold GeneratedLambdaReading.ihGenerate in hi.
  destruct(nth i(ctorKinds x)FieldOrdinary)as[|t tele]eqn:hk;try discriminate.
  unfold ihParts in hi;destruct(openPisAtFvars _ _ _)as[[vs leaf]|]eqn:ho;try discriminate;
    cbn[optionBind fst snd]in hi;destruct(recOf t)as[r|]eqn:hr;try discriminate;inversion hi;subst ih.
  exists t,tele,vs,leaf,r;repeat split;assumption||reflexivity.
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma old_read:forall e dep,Scoped dep e->forall ys rho,
  interp cval env phi(HoleMonotonicity.consList ys rho)(readAt(dep+length ys)e)=interp cval env phi rho(readAt dep e).
Proof.
  intros e dep[he hb]ys rho;unfold readAt;rewrite closeN_add by lia;rewrite interp_liftN;apply interp_ext.
  apply ParameterTelescopeReading.shiftE_consList.
Qed.
Theorem openers_read:forall n e dep fvs leaf,openPisAtFvars n e dep=Some(fvs,leaf)->forall ys rho,length ys=n->
  map(fun a=>interp cval env phi(HoleMonotonicity.consList ys rho)(readAt(dep+n)a))fvs=ys.
Proof.
  intros n e dep fvs leaf ho ys rho hys;destruct(openPisAtFvars_vars n e dep fvs leaf ho)as[hlen hvars].
  rewrite <-(FormerReplacementReading.map_seq_nth Expr fvs defaultExpr)at 1;rewrite map_map.
  transitivity(map(fun i=>nth i ys(P.pt C M))(seq 0(length ys)));[|apply FormerReplacementReading.map_seq_nth].
  rewrite hlen,hys;apply map_ext_in;intros i hi;apply in_seq in hi.
  destruct(hvars i(nth i fvs defaultExpr)ltac:(apply nth_error_nth';lia))as[ty he];rewrite he.
  cbn[readAt closeN interp];replace(0+(dep+n-1-(dep+i)))with(length ys-1-i)by lia.
  apply BlockParameterValues.consList_nth;lia.
Qed.
Theorem generated_ih_app:forall tele w dep fvs leaf r us pvars np field,
  openPisAtFvars tele w dep=Some(fvs,leaf)->Scoped dep w->Scoped dep field->
  fvarRange(mkAppN(EConst r us)(pvars++skipn np(getAppArgs leaf)++[mkAppN field fvs]))<=dep+tele->
  forall rho ys,HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))ys->
  let sigma:=HoleMonotonicity.consList ys rho in
  SpineModel.apps(interp cval env phi rho(readAt dep
    (closeLams(map fvarTypeD fvs)dep(mkAppN(EConst r us)(pvars++skipn np(getAppArgs leaf)++[mkAppN field fvs])))))ys=
  SpineModel.apps(interp cval env phi sigma(EConst r us))
    (map(fun a=>interp cval env phi sigma(readAt(dep+tele)a))pvars++
     map(fun a=>interp cval env phi sigma(readAt(dep+tele)a))(skipn np(getAppArgs leaf))++
     [SpineModel.apps(interp cval env phi rho(readAt dep field))ys]).
Proof.
  intros tele w dep fvs leaf r us pvars np field ho hw hfield hb rho ys hys.
  destruct(OpenTelescopeReading.fields_scoped tele w dep fvs leaf ho hw)as[hlen[hfields hleaf]].
  assert(hbound:fvarRange(mkAppN(EConst r us)(pvars++skipn np(getAppArgs leaf)++[mkAppN field fvs]))<=dep+length(map fvarTypeD fvs))by(rewrite length_map,hlen;exact hb).
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hys)as hylen.
  rewrite ConstructorFieldInvariants.readFields_length,length_map,hlen in hylen.
  unfold ST;rewrite GeneratedLambdaReading.closeLams_app by assumption;rewrite length_map,hlen.
  unfold readAt;rewrite closeN_mkAppN,SpineModel.interp_apps;cbn[closeN];rewrite !map_app;cbn[map].
  rewrite closeN_mkAppN,SpineModel.interp_apps;rewrite !map_map.
  pose proof(openers_read tele w dep fvs leaf ho ys rho hylen)as hopen;unfold ST,readAt in hopen;rewrite hopen.
  pose proof(old_read field dep hfield ys rho)as hfield';unfold ST,readAt in hfield';rewrite hylen in hfield';rewrite hfield';reflexivity.
Qed.
End Reading.
End GeneratedIHReading.
Print Assumptions GeneratedIHReading.generated_ih_app.
