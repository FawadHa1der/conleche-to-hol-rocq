(** The actual nestContainer filter is stable under fresh environment
    extension once every advertised constructor name already resolves.
    This closure condition matters: lookup preservation alone would allow
    a previously missing advertised constructor to become visible later.
    Full accepted constructor batches must supply it at installation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity StoredLfpDatum StoredContainerCoverage.
Import ListNotations.
Unset Implicit Arguments.
Module StoredContainerGrowth.
Import BlockInstallation BlockPositivity.
Module D:=StoredLfpDatum.
Module Coverage:=StoredContainerCoverage.
Definition ConstructorNames env:=forall n cv caps,Env_find env n=Some(CIInd cv caps)->
  Forall(fun c=>exists ci,Env_find env c=Some ci)(caps_ctors caps).
Section Growth.
Variables(old next:Env)(ctx ctx':NestCtx).
Hypothesis lookup:forall n ci,Env_find old n=Some ci->Env_find next n=Some ci.
Hypothesis find_old:forall n,ctxFind ctx n=Env_find old n.
Hypothesis find_next:forall n,ctxFind ctx' n=Env_find next n.
Lemma filter:forall c ns,
  Forall(fun n=>exists ci,Env_find old n=Some ci)ns->
  filterMap(fun n=>optionBind(ctxFind ctx n)(nestCtorEntry c))ns=
  filterMap(fun n=>optionBind(ctxFind ctx' n)(nestCtorEntry c))ns.
Proof.
  intros c ns h;induction h as[|n ns hn ht ih];[reflexivity|].
  destruct hn as[ci hf];cbn[filterMap];rewrite find_old,find_next,hf,(lookup n ci hf),ih;reflexivity.
Qed.
Theorem container:ConstructorNames old->forall n cv caps,Env_find old n=Some(CIInd cv caps)->
  nestContainer ctx n=nestContainer ctx' n.
Proof.
  intros complete n cv caps hf;unfold nestContainer;rewrite find_old,find_next,hf,(lookup n _ hf).
  rewrite(filter n(caps_ctors caps)(complete n cv caps hf));reflexivity.
Qed.
Lemma member_visible:forall V(datum:D.Data V),Coverage.BlockOk old ctx datum->forall m,m<D.members datum->
  exists cv caps,Env_find old(D.member datum m)=Some(CIInd cv caps).
Proof.
  intros V datum h m hm.
  destruct(Coverage.constructors old ctx datum h m hm)as[np[cs[hc rest]]].
  destruct(Coverage.container_find ctx(D.member datum m)np cs hc)as[cv[caps hf]].
  rewrite find_old in hf;exists cv,caps;exact hf.
Qed.
Theorem block:ConstructorNames old->forall V(datum:D.Data V),
  Coverage.BlockOk old ctx datum->Coverage.BlockOk next ctx' datum.
Proof.
  intros complete V datum h;constructor.
  - exact(Coverage.names_unique old ctx datum h).
  - intros m hm cv caps hf.
    destruct(member_visible V datum h m hm)as[cv0[caps0 hf0]].
    pose proof(lookup _ _ hf0)as hf';rewrite hf in hf';inversion hf';subst cv0 caps0.
    exact(Coverage.all_names old ctx datum h m hm cv caps hf0).
  - intros c hc;destruct(Coverage.constructors old ctx datum h c hc)as[np[cs[hcs[hl hs]]]].
    destruct(member_visible V datum h c hc)as[cv[caps hf]].
    exists np,cs;split;[rewrite <-(container complete _ _ _ hf);exact hcs|split;[exact hl|]].
    intros j ctor nf hj;apply lookup;exact(hs j ctor nf hj).
  - intros c hc np hcs.
    destruct(member_visible V datum h c hc)as[cv0[caps0 hf0]].
    rewrite <-(container complete _ _ _ hf0)in hcs.
    destruct(Coverage.no_constructors old ctx datum h c hc np hcs)as[cv[caps[hf[hu[hp hm]]]]].
    exists cv,caps;split;[apply lookup;exact hf|split;[exact hu|split;[exact hp|]]].
    intros m hmb;destruct(hm m hmb)as[cvm[capsm[hfm he]]];exists cvm,capsm;split;[apply lookup;exact hfm|exact he].
Qed.
End Growth.
End StoredContainerGrowth.
Print Assumptions StoredContainerGrowth.block.
