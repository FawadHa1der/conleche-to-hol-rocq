(** A checked constructor's raw return parameters remain the actual
    parameter arguments after the full runtime telescope is instantiated.
    This connects fireCheck's parameter comparands to piResidual's result
    application. Replacements are source bound-variable-closed terms. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity IotaExecution
  SourceIdentitySpines ParameterSpines ReplacementSpines.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorResidualSyntax.
Import BlockInstallation BlockPositivity ParameterSpines ReplacementSpines.
Module B:=InductiveBlocks.
Lemma residual_inst:forall args T,IotaExecution.piResidual T args=instPisWith args T.
Proof. induction args;intros T;[reflexivity|destruct T;cbn[IotaExecution.piResidual instPisWith];try reflexivity;apply IHargs]. Qed.
Lemma substitution_closed:forall args e off,bvarBound e<=off->substParams e args off=e.
Proof.
  induction args as[|a args ih];intros e off he;[reflexivity|].
  cbn[substParams];rewrite SourceIdentitySpines.instantiate1_closed by lia;apply ih;exact he.
Qed.
Lemma parameter:forall args i,Forall(fun a=>bvarBound a=0)args->i<length args->
  substParams(EBVar(length args-1-i))args 0=nth i args(EBVar 0).
Proof.
  induction args as[|a args ih];intros i ha hi;[cbn in hi;lia|].
  inversion ha as[|? ? hba hbs];subst;destruct i as[|i].
  - replace(length(a::args)-1-0)with(length args)by(cbn;lia).
    cbn[substParams Nat.add instantiate1];rewrite Nat.eqb_refl,substitution_closed by lia;reflexivity.
  - replace(length(a::args)-1-S i)with(length args-1-i)by(cbn;lia).
    cbn[substParams Nat.add instantiate1].
    assert(he:(length args-1-i=?length args)=false)by(apply Nat.eqb_neq;cbn in hi;lia).
    assert(hl:(length args <? length args-1-i)=false)by(apply Nat.ltb_ge;lia).
    rewrite he,hl;apply ih;[exact hbs|cbn in hi;lia].
Qed.
Lemma nth_prefix:forall(A:Type)n(xs:list A)(default:A),n<=length xs->
  map(fun i=>nth i xs default)(seq 0 n)=firstn n xs.
Proof.
  intros A n;induction n as[|n ih];intros[|x xs]z hn;try reflexivity;[cbn in hn;lia|].
  cbn[seq firstn map nth];rewrite <-(seq_shift n 0),map_map;cbn[nth];rewrite ih by(cbn in hn;lia);reflexivity.
Qed.
Theorem parameters:forall args np nf,length args=np+nf->Forall(fun a=>bvarBound a=0)args->
  map(fun e=>substParams e args 0)(structPsAt nf np)=firstn np args.
Proof.
  intros args np nf hn ha;unfold structPsAt;rewrite map_map.
  transitivity(map(fun i=>nth i args(EBVar 0))(seq 0 np));[apply map_ext_in;intros i hi;apply in_seq in hi|apply nth_prefix;lia].
  replace(nf+np-1-i)with(length args-1-i)by lia;apply parameter;[exact ha|lia].
Qed.
Theorem residual:forall T args fields body result,
  B.stripPis(length args)T=Some(fields,body)->IotaExecution.piResidual T args=Some result->
  result=substParams body args 0.
Proof.
  intros T args fields body result hs hr;rewrite residual_inst in hr.
  destruct(instPisWith_strip args T result 0 fields body ltac:(rewrite Nat.add_0_r;exact hs)hr)as[fs he].
  cbn[B.stripPis]in he;inversion he;reflexivity.
Qed.
Theorem result:forall T args fields body output name us np nf ni,
  length args=np+nf->Forall(fun a=>bvarBound a=0)args->
  B.stripPis(np+nf)T=Some(fields,body)->getAppFn body=EConst name us->
  length(getAppArgs body)=np+ni->firstn np(getAppArgs body)=structPsAt nf np->
  IotaExecution.piResidual T args=Some output->
  getAppFn output=EConst name us /\length(getAppArgs output)=np+ni /\
  firstn np(getAppArgs output)=firstn np args /\length(skipn np(getAppArgs output))=ni.
Proof.
  intros T args fields body output name us np nf ni hn ha hs hh hlen hp hr.
  rewrite(residual T args fields body output ltac:(rewrite hn;exact hs)hr).
  rewrite <-(mkAppN_getApp body),hh,substParams_apps,substParams_const.
  rewrite getAppFn_apps,getAppArgs_apps;cbn[getAppFn getAppArgs app].
  rewrite length_map,hlen;split;[reflexivity|split;[reflexivity|split]].
  - rewrite firstn_map,hp;exact(parameters args np nf hn ha).
  - rewrite length_skipn,length_map,hlen;lia.
Qed.
End ConstructorResidualSyntax.
Print Assumptions ConstructorResidualSyntax.result.
