(** Well-denotation of one selected projection body. Other fields need
    not have firing guards, so whole-table well-denotation would be a
    stronger and inappropriate premise for a single projection. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockTail
  BlockPositivity OpenSyntaxFacts HoleMono CtorReturn SpecializedTelescopeDomains SourceFrame
  SourceProjectionReading SourceTableSubstitution SourceTableDomains SourceTableParameters
  SourceTableParameterFrame SourceTableDomainFrame.
Import ListNotations BlockPositivity UniformBlockInstall.
Unset Implicit Arguments.
Module SourceTableSelected.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Module D:=SourceTableDomains.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Fixpoint At(fs:list Expr)(rho:nat->V)(xs:list V)(i:nat):Prop:=match fs,xs,i with
  | f::fs,x::xs,0=>WellDenoted cval env phi rho f
  | f::fs,x::xs,S i=>At fs(push x rho)xs i
  | _,_,_=>True end.
Theorem selected:forall fs xs i f x,nth_error fs i=Some f->nth_error xs i=Some x->forall rho,
  At fs rho xs i<->WellDenoted cval env phi(HM.consList(firstn i xs)rho)f.
Proof.
  induction fs;intros xs i f x hf hx rho;destruct xs;destruct i;cbn[nth_error]in hf,hx;try discriminate.
  - inversion hf;subst;reflexivity.
  - exact(IHfs xs i f x hf hx(push v rho)).
Qed.
Theorem substituted:forall fs,Forall(fun f=>hasFvar f=false)fs->forall v,hasFvar v=false->forall prior rho xs i,
  WellDenoted cval env phi rho v->
  (At(D.substituteFields v(length prior)fs)(HM.consList prior rho)xs i<->
   At fs(HM.consList prior(push(interp cval env phi rho v)rho))xs i).
Proof.
  intros fs hf;induction hf as[|f fs hf hfs ih];intros v hv prior rho[|x xs][|i]hw;try reflexivity.
  - exact(SourceTableSubstitution.denotation_under cval env phi f v prior rho hf hv hw).
  - cbn[D.substituteFields At].
    rewrite <-(SpecializedTelescopeDomains.push_consList V prior x rho),
      <-(SpecializedTelescopeDomains.push_consList V prior x(push(interp cval env phi rho v)rho)).
    replace(S(length prior))with(length(prior++[x]))by(rewrite length_app;cbn[length];lia).
    exact(ih v hv(prior++[x])rho xs i hw).
Qed.
Theorem compiled:forall n t k e bodies fs tail,
  structProjBodiesGo t n k e=Some bodies->B.stripPis n e=Some(fs,tail)->hasFvar e=false->
  (forall j,k<=j<k+n->exists entry,Env_findProj env t j=Some entry)->forall i body,
  nth_error bodies i=Some body->forall rho,
  WellDenoted cval env phi rho body<->At fs rho(map(fun j=>field(S j)(rho 0))(seq k n))i.
Proof.
  induction n;intros t k e bodies fs tail hr hs hf visible i body hb rho.
  - cbn[structProjBodiesGo]in hr;inversion hr;subst bodies;destruct i;discriminate.
  - destruct e;try discriminate;cbn[B.stripPis]in hs.
    destruct(B.stripPis n e2)as[[gs z]|]eqn:ht;try discriminate;inversion hs;subst fs z.
    cbn[structProjBodiesGo]in hr;destruct(structProjBodiesGo t n(S k)(instantiate1Lift e2(structProjArgP t k)0))as[rest|]eqn:hrest;try discriminate.
    inversion hr;subst bodies;cbn[hasFvar]in hf;apply orb_false_iff in hf as[hA hB].
    destruct i;cbn[nth_error]in hb;[inversion hb;subst;reflexivity|].
    cbn[seq map At].
    rewrite(IHn t(S k)(instantiate1Lift e2(structProjArgP t k)0)rest
      (D.substituteFields(structProjArgP t k)0 gs)(instantiate1Lift tail(structProjArgP t k)n)hrest
      (D.strip_substitute n e2 gs tail ht(structProjArgP t k)0)
      (SourceTableSubstitution.substitute_free e2(structProjArgP t k)0 hB eq_refl)
      ltac:(intros j hj;apply visible;lia)i body hb rho).
    assert(hv:WellDenoted cval env phi rho(structProjArgP t k))by(split;[apply visible;lia|exact I]).
    exact(substituted gs(D.strip_closed n e2 gs tail ht hB)(structProjArgP t k)eq_refl[]rho
      (map(fun j=>field(S j)(rho 0))(seq(S k)n))i hv).
Qed.
Theorem parameters:forall args e pds body n fs leaf result gs tail,
  B.stripPis(length args)e=Some(pds,body)->B.stripPis n body=Some(fs,leaf)->
  instPisAtLift args e=Some result->B.stripPis n result=Some(gs,tail)->
  hasFvar e=false->Forall(fun a=>hasFvar a=false)args->forall rho xs i,
  Forall(WellDenoted cval env phi rho)args->
  (At gs rho xs i<->At fs(HM.consList(map(interp cval env phi rho)args)rho)xs i).
Proof.
  induction args as[|a args ih];intros e pds body n fs leaf result gs tail hp hf hr hg he ha rho xs i hw.
  - cbn[instPisAtLift]in hr;inversion hr;subst result;cbn[B.stripPis]in hp;inversion hp;subst pds body.
    rewrite hf in hg;inversion hg;subst;reflexivity.
  - destruct e;try discriminate;cbn[B.stripPis length]in hp.
    destruct(B.stripPis(length args)e2)as[[ps b]|]eqn:ht;try discriminate;inversion hp;subst pds b.
    cbn[hasFvar]in he;apply orb_false_iff in he as[hA hB];inversion ha as[|a' args' hfa hfas];subst;
      inversion hw as[|a' args' hwa hwas];subst.
    rewrite(ih(instantiate1Lift e2 a 0)(D.substituteFields a 0 ps)(instantiate1Lift body a(length args))
      n(D.substituteFields a(length args)fs)(instantiate1Lift leaf a(length args+n))result gs tail
      (D.strip_substitute _ _ _ _ ht a 0)(D.strip_substitute _ _ _ _ hf a(length args))hr hg
      (SourceTableSubstitution.substitute_free e2 a 0 hB hfa)hfas rho xs i hwas).
    pose proof(D.strip_closed _ _ _ _ hf(SourceTableParameters.tail_closed _ _ _ _ ht hB))as hfs.
    pose proof(substituted fs hfs a hfa(map(interp cval env phi rho)args)rho xs i hwa)as hd.
    rewrite length_map in hd;exact hd.
Qed.
Theorem base:forall fs k,SourceTableDomainFrame.Bound k fs->forall ps rho rho',length ps=k->forall xs i,
  At fs(HM.consList ps rho)xs i<->At fs(HM.consList ps rho')xs i.
Proof.
  induction fs as[|f fs ih];intros k hs ps rho rho' hp[|x xs][|i];try reflexivity.
  - destruct hs as[hb hs];apply WellDenoted_bounded_ext with(k:=k).
    + exact(proj2(SourceFrame.bounded_spec f k)hb).
    + intros j hj;apply ConstructorReturnReading.consList_low;rewrite hp;exact hj.
  - destruct hs as[hb hs];cbn[At].
    rewrite <-(SpecializedTelescopeDomains.push_consList V ps x rho),
      <-(SpecializedTelescopeDomains.push_consList V ps x rho').
    apply(ih(S k)hs(ps++[x])rho rho');rewrite length_app,hp;cbn[length];lia.
Qed.
Theorem generated:forall t np nf cty bodies pds raw fs leaf,
  structProjBodies t np nf cty=Some bodies->B.stripPis np cty=Some(pds,raw)->
  B.stripPis nf raw=Some(fs,leaf)->hasFvar cty=false->looseBVarsBounded 0 cty=true->
  (forall j,j<nf->exists entry,Env_findProj env t j=Some entry)->forall i body,
  nth_error bodies i=Some body->forall ps major rho baseFrame,length ps=np->
  WellDenoted cval env phi(SourceProjectionReading.bodyFrame ps major rho)body<->
  At fs(HM.consList ps baseFrame)(map(fun j=>field(S j)major)(seq 0 nf))i.
Proof.
  intros t np nf cty bodies pds raw fs leaf hr hp hf hc hb visible i body hbody ps major rho baseFrame hps.
  set(frame:=SourceProjectionReading.bodyFrame ps major rho).
  unfold structProjBodies in hr;destruct(instPisAtLift(structProjPs np)cty)as[result|]eqn:hi;[|discriminate].
  change(structProjBodiesGo t nf 0 result=Some bodies)in hr.
  assert(hl:length(structProjPs np)=np)by(unfold structProjPs;rewrite length_map,length_seq;reflexivity).
  assert(hp':B.stripPis(length(structProjPs np))cty=Some(pds,raw))by(rewrite hl;exact hp).
  destruct(SourceTableParameters.strip _ _ _ _ _ _ _ _ hp' hf hi)as[gs[tail hg]].
  pose proof(SourceTableParameters.result_closed _ _ _ hi hc(SourceTableParameterFrame.closed np))as hresult.
  rewrite(compiled nf t 0 result bodies gs tail hr hg hresult ltac:(intros j hj;apply visible;lia)i body hbody frame).
  assert(hzero:frame 0=major)by reflexivity;rewrite hzero.
  rewrite(parameters(structProjPs np)cty pds raw nf fs leaf result gs tail hp' hf hi hg hc
    (SourceTableParameterFrame.closed np)frame(map(fun j=>field(S j)major)(seq 0 nf))i
    (SourceTableParameterFrame.denoted cval env phi np frame)).
  unfold frame at 1;rewrite(SourceTableParameterFrame.arguments cval env phi np ps major rho hps).
  pose proof(proj2(SourceTableDomainFrame.strip_bound _ _ _ _ hp 0(proj1(SourceFrame.bounded_spec cty 0)hb)))as hraw.
  pose proof(proj1(SourceTableDomainFrame.strip_bound _ _ _ _ hf np hraw))as hfields.
  exact(base fs np hfields ps frame baseFrame hps _ i).
Qed.
End Reading.
End SourceTableSelected.
Print Assumptions SourceTableSelected.generated.
