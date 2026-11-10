(** Selected generated projection typing from a fitted original payload.
    Only dependency-relevant earlier fields must agree with projections;
    erased unused fields may differ. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockPositivity BlockTail
  HoleMono CtorReturn PrefixParameterValues SourceProjectionReading SourceTableDomains
  SourceTableBodies SourceTableSelected SourceTableUnused SourceRawTelescope.
Import ListNotations BlockPositivity UniformBlockInstall.
Unset Implicit Arguments.
Module SourceProjectionPayload.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Module D:=SourceTableDomains.
Section Payload.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Definition projected(major:V)n:=map(fun j=>field(S j)major)(seq 0 n).
Lemma projected_nth:forall major n i,i<n->nth_error(projected major n)i=Some(field(S i)major).
Proof.
  intros major n i hi;unfold projected;rewrite nth_error_map,nth_error_seq.
  assert(hb:(i<?n)=true)by(apply Nat.ltb_lt;exact hi);rewrite hb;reflexivity.
Qed.
Lemma domain_value:forall fs xs i f x,nth_error fs i=Some f->nth_error xs i=Some x->forall rho,
  nth_error(D.values cval env phi fs rho xs)i=Some(interp cval env phi(HM.consList(firstn i xs)rho)f).
Proof.
  induction fs;intros xs i f x hf hx rho;destruct xs;destruct i;cbn[nth_error]in hf,hx;try discriminate.
  - inversion hf;subst;reflexivity.
  - exact(IHfs xs i f x hf hx(push v rho)).
Qed.
Theorem selected:forall t np nf cty bodies pds raw fs leaf,
  structProjBodies t np nf cty=Some bodies->B.stripPis np cty=Some(pds,raw)->
  B.stripPis nf raw=Some(fs,leaf)->hasFvar cty=false->looseBVarsBounded 0 cty=true->
  (forall j,j<nf->exists entry,Env_findProj env t j=Some entry)->forall ps major rho base xs i f x body,
  length ps=np->SourceRawTelescope.Good cval env phi fs(HM.consList ps base)->
  HM.SpineFit cval env phi(HM.consList ps base)fs xs->nth_error fs i=Some f->nth_error xs i=Some x->
  nth_error bodies i=Some body->field(S i)major=x->
  (forall j,j<i->structUsedLater cty np j=true->nth j xs pt=field(S j)major)->
  WellDenoted cval env phi(SourceProjectionReading.bodyFrame ps major rho)body /\
  IsTy(interp cval env phi(SourceProjectionReading.bodyFrame ps major rho)body) /\
  field(S i)major ∈ˢ interp cval env phi(SourceProjectionReading.bodyFrame ps major rho)body.
Proof.
  intros t np nf cty bodies pds raw fs leaf hr hp hf hc hb visible ps major rho base xs i f x body
    hps hgood hfit hfi hxi hbody hfield agree.
  pose proof(proj1(B.stripPis_rebuild _ _ _ _ hf))as hfs.
  assert(hi:i<nf)by(rewrite <-hfs;apply nth_error_Some;rewrite hfi;discriminate).
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hfit)as hxs;rewrite hfs in hxs.
  set(ys:=projected major nf).
  assert(hys:length ys=nf)by(unfold ys,projected;rewrite length_map,length_seq;reflexivity).
  assert(hyi:nth_error ys i=Some(field(S i)major))by(apply projected_nth;exact hi).
  destruct(SourceRawTelescope.selected cval env phi fs(HM.consList ps base)xs hgood hfit i f x hfi hxi)
    as[hw[ht hm]].
  destruct(SourceTableUnused.domain cval env phi np nf cty pds raw fs leaf i f hp hf hc hfi
    (firstn i xs)(firstn i ys)(HM.consList ps base)
    ltac:(rewrite length_firstn,hxs,Nat.min_l;lia)ltac:(rewrite length_firstn,hys,Nat.min_l;lia)
    ltac:(intros j hj hu;rewrite !PrefixParameterValues.nth_firstn by exact hj;unfold ys;
      rewrite(nth_error_nth _ _ pt(projected_nth major nf j ltac:(lia)));apply agree;assumption))as[he hd].
  destruct(SourceTableBodies.generated cval env phi t np nf cty bodies pds raw fs leaf hr hp hf hc hb visible ps major rho base hps)
    as[hvalues _].
  change(map(interp cval env phi(SourceProjectionReading.bodyFrame ps major rho))bodies=
    D.values cval env phi fs(HM.consList ps base)ys)in hvalues.
  pose proof(f_equal(fun vs=>nth_error vs i)hvalues)as hvalue.
  cbn beta in hvalue.
  rewrite nth_error_map,hbody,(domain_value fs ys i f(field(S i)major)hfi hyi)in hvalue;
    cbn[option_map]in hvalue;injection hvalue as hvalue.
  split.
  - apply(proj2(SourceTableSelected.generated cval env phi t np nf cty bodies pds raw fs leaf
      hr hp hf hc hb visible i body hbody ps major rho base hps)).
    apply(proj2(SourceTableSelected.selected cval env phi fs ys i f(field(S i)major)hfi hyi _)).
    exact(proj1 hd hw).
  - rewrite hvalue,<-he,hfield;exact(conj ht hm).
Qed.
End Payload.
End SourceProjectionPayload.
Print Assumptions SourceProjectionPayload.selected.
