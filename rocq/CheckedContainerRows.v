(** Every checked constructor survives the source container filter in its
    advertised order. Empty constructor groups retain the parameter count. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity CtorCheckFacts.
Import ListNotations.
Unset Implicit Arguments.
Module CheckedContainerRows.
Import BlockInstallation BlockPositivity.
Lemma entry:forall ops env0 env name lps np ni s prop large cv nf former cv' sorts,
  checkSumCtor ops env0 env name lps np ni s prop large cv nf former=ret(cv',sorts)->
  nestCtorEntry name(CICtor cv np nf)=Some(cv,(np,nf)).
Proof.
  intros ops env0 env name lps np ni s prop large cv nf former cv' sorts run.
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run)
    as[he[checked[bs[body[ps[ptail[qs[qtail[fs[rest[strip[head more]]]]]]]]]]]].
  unfold nestCtorEntry;rewrite strip,head,Name_eqb_refl;reflexivity.
Qed.
Lemma filter:forall cs ctx name np,
  (forall cv nf,In(cv,nf)cs->ctxFind ctx(cv_name cv)=Some(CICtor cv np nf) /\
    nestCtorEntry name(CICtor cv np nf)=Some(cv,(np,nf)))->
  filterMap(fun n=>optionBind(ctxFind ctx n)(nestCtorEntry name))(map(fun ca=>cv_name(fst ca))cs)=
    map(fun ca=>(fst ca,(np,snd ca)))cs.
Proof.
  induction cs as[|[cv nf]cs ih];intros ctx name np checked;[reflexivity|].
  destruct(checked cv nf(or_introl eq_refl))as[lookup accepted].
  cbn[map fst snd filterMap];rewrite lookup;cbn[optionBind];rewrite accepted.
  rewrite(ih ctx name np);[reflexivity|intros c n hc;apply checked;right;exact hc].
Qed.
Theorem container:forall ctx name cv caps np cs,
  ctxFind ctx name=Some(CIInd cv caps)->caps_ctors caps=map(fun ca=>cv_name(fst ca))cs->caps_nparams caps=np->
  (forall ctor nf,In(ctor,nf)cs->ctxFind ctx(cv_name ctor)=Some(CICtor ctor np nf) /\
    nestCtorEntry name(CICtor ctor np nf)=Some(ctor,(np,nf)))->
  nestContainer ctx name=Some(np,cs).
Proof.
  intros ctx name cv caps np cs lookup advertised params checked.
  unfold nestContainer;rewrite lookup,advertised,(filter cs ctx name np checked).
  destruct cs as[|[ctor nf]cs];[rewrite params;reflexivity|].
  cbn[map fst snd];rewrite map_map.
  assert(same:map(fun ca:ConstantVal*nat=>(fst ca,snd ca))cs=cs).
  { rewrite <-map_id with(l:=cs)at 2;apply map_ext;intros[c n];reflexivity. }
  change(Some(np,(ctor,nf)::map(fun ca:ConstantVal*nat=>(fst ca,snd ca))cs)=Some(np,(ctor,nf)::cs)).
  rewrite same;reflexivity.
Qed.
End CheckedContainerRows.
Print Assumptions CheckedContainerRows.container.
