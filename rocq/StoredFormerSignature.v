(** The typed former telescope accompanying a recorded LFP clause. This
    is constructed from the installed declaration's type reading; it is
    neither a set-theoretic primitive nor an acceptance assumption. Its
    frozen domains make it persistent under later environment extension. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts StoredLfpDatum SourceModelExtension.
Import ListNotations.
Unset Implicit Arguments.
Module StoredFormerSignature.
Module D:=StoredLfpDatum.
Section Signature.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition Holds(datum:D.Data V)(cval:Name->(Name->nat)->V):Prop:=
  forall m,m<D.members datum->forall psi rho,exists tail,
    let ty:=InductiveBlocks.mkPis(D.ownParams datum m psi++D.indexFields datum m psi)tail in
    WellDenoted(D.frozenValues datum)(D.frozenEnv datum)psi rho ty /\
    cval(D.member datum m)psi ∈ˢ interp(D.frozenValues datum)(D.frozenEnv datum)psi rho ty.
Theorem from_model:forall env(model:EnvModel env)datum,
  (forall m,m<D.members datum->exists cv caps,Env_find env(D.member datum m)=Some(CIInd cv caps) /\
    forall psi rho,exists tail,
      let ty:=InductiveBlocks.mkPis(D.ownParams datum m psi++D.indexFields datum m psi)tail in
      WellDenoted(D.frozenValues datum)(D.frozenEnv datum)psi rho ty /\
      interp(em_cval model)env psi rho(cv_type cv)=interp(D.frozenValues datum)(D.frozenEnv datum)psi rho ty)->
  Holds datum(em_cval model).
Proof.
  intros env model datum reading m hm psi rho.
  destruct(reading m hm)as[cv[caps[hfind read]]];destruct(read psi rho)as[tail[hw he]].
  exists tail;split;[exact hw|].
  destruct(@Env_find_In _ _ _ hfind)as[hin hn].
  pose proof(proj2(em_mem model(CIInd cv caps)hin psi rho))as hv.
  change(em_cval model(cv_name cv)psi ∈ˢ interp(em_cval model)env psi rho(cv_type cv))in hv.
  change(cv_name cv=D.member datum m)in hn.
  rewrite hn,he in hv;exact hv.
Qed.
Theorem values:forall datum cval nextval,
  (forall m,m<D.members datum->forall psi,nextval(D.member datum m)psi=cval(D.member datum m)psi)->
  Holds datum cval->Holds datum nextval.
Proof.
  intros datum cval nextval same old m hm psi rho;destruct(old m hm psi rho)as[tail[hw hv]].
  exists tail;split;[exact hw|rewrite same by exact hm;exact hv].
Qed.
Theorem extension:forall env cval next nextval datum,
  SourceModelExtension.Holds env cval next nextval->
  (forall m,m<D.members datum->exists ci,Env_find env(D.member datum m)=Some ci)->
  Holds datum cval->Holds datum nextval.
Proof.
  intros env cval next nextval datum growth visible old;apply(values datum cval nextval);[|exact old].
  intros m hm psi;destruct(visible m hm)as[ci hf];exact(SourceModelExtension.leaf env cval next nextval growth _ ci hf psi).
Qed.
End Signature.
End StoredFormerSignature.
Print Assumptions StoredFormerSignature.from_model.
Print Assumptions StoredFormerSignature.extension.
