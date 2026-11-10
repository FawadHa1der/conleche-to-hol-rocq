(** Complete generated projection bodies denote the original constructor
    field domains after its parameter values and receiver fields are
    substituted, independently of the surrounding runtime base frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics OpenSyntaxFacts BlockParts BlockTail HoleMono
  SourceFrame SourceProjectionReading SourceTableDomains SourceTableParameters
  SourceTableParameterFrame SourceTableDomainFrame.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTableBodies.
Import UniformBlockInstall.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Module D:=SourceTableDomains.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem generated:forall t np nf cty bodies pds body fs leaf,
  structProjBodies t np nf cty=Some bodies->B.stripPis np cty=Some(pds,body)->
  B.stripPis nf body=Some(fs,leaf)->hasFvar cty=false->looseBVarsBounded 0 cty=true->
  (forall j,j<nf->exists entry,Env_findProj env t j=Some entry)->forall ps major rho base,length ps=np->
  let frame:=SourceProjectionReading.bodyFrame ps major rho in
  let fields:=map(fun j=>field(S j)major)(seq 0 nf)in
  map(interp cval env phi frame)bodies=D.values cval env phi fs(HM.consList ps base)fields /\
  (Forall(WellDenoted cval env phi frame)bodies<->D.Denoted cval env phi fs(HM.consList ps base)fields).
Proof.
  intros t np nf cty bodies pds body fs leaf hr hp hf hc hb visible ps major rho base hps.
  cbn zeta;set(frame:=SourceProjectionReading.bodyFrame ps major rho).
  unfold structProjBodies in hr;destruct(instPisAtLift(structProjPs np)cty)as[result|]eqn:hi;[|discriminate].
  change(structProjBodiesGo t nf 0 result=Some bodies)in hr.
  assert(hl:length(structProjPs np)=np)by(unfold structProjPs;rewrite length_map,length_seq;reflexivity).
  assert(hp':B.stripPis(length(structProjPs np))cty=Some(pds,body))by(rewrite hl;exact hp).
  destruct(SourceTableParameters.strip _ _ _ _ _ _ _ _ hp' hf hi)as[gs[tail hg]].
  pose proof(SourceTableParameters.result_closed _ _ _ hi hc(SourceTableParameterFrame.closed np))as hresult.
  pose proof(D.compiled_values cval env phi nf t 0 result bodies gs tail hr hg hresult frame)as value_read.
  pose proof(D.compiled_denotation cval env phi nf t 0 result bodies gs tail hr hg hresult
    ltac:(intros j hj;apply visible;lia)frame)as denoted_read.
  assert(hzero:frame 0=major)by reflexivity;rewrite hzero in value_read,denoted_read.
  destruct(SourceTableParameters.parameters cval env phi(structProjPs np)cty pds body nf fs leaf result gs tail
    hp' hf hi hg hc(SourceTableParameterFrame.closed np)frame
    (map(fun j=>field(S j)major)(seq 0 nf))(SourceTableParameterFrame.denoted cval env phi np frame))as[params_value params_denoted].
  unfold frame in params_value,params_denoted;rewrite(SourceTableParameterFrame.arguments cval env phi np ps major rho hps)in params_value,params_denoted;fold frame in params_value,params_denoted.
  pose proof(proj2(SourceTableDomainFrame.strip_bound _ _ _ _ hp 0(proj1(SourceFrame.bounded_spec cty 0)hb)))as hbody.
  pose proof(proj1(SourceTableDomainFrame.strip_bound _ _ _ _ hf np hbody))as hfields.
  destruct(SourceTableDomainFrame.base cval env phi fs np hfields ps frame base hps
    (map(fun j=>field(S j)major)(seq 0 nf)))as[base_value base_denoted].
  split;[rewrite value_read,params_value;exact base_value|rewrite denoted_read,params_denoted;exact base_denoted].
Qed.
End Reading.
End SourceTableBodies.
Print Assumptions SourceTableBodies.generated.
