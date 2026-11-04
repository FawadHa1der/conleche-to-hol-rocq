(** Splitting the actual former opening preserves the raw index domains.
    Closing the opened source variables yields exactly the stored de Bruijn
    telescope, so no semantic injectivity or inhabited-domain premise is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono FlatTeleAcc
  SpecializedTelescopeDomains OpenCanonicalContext FlatConstructorInstall.
Import ListNotations.
Unset Implicit Arguments.
Module IndexOpening.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono.
Lemma split_open:forall n e dep k fvs leaf,openPisAtFvars(n+k)e dep=Some(fvs,leaf)->
  exists params body indices,openPisAtFvars n e dep=Some(params,body) /\
    openPisAtFvars k body(dep+n)=Some(indices,leaf) /\fvs=params++indices.
Proof.
  induction n;intros e dep k fvs leaf ho.
  - exists[],e,fvs;rewrite Nat.add_0_r;auto.
  - destruct e;cbn[Nat.add openPisAtFvars]in ho;try discriminate;
      destruct(openPisAtFvars(n+k)(instantiate1 e2(EFVar dep e1)0)(S dep))as[[vs rest]|]eqn:hh;try discriminate;
      inversion ho;subst fvs rest.
    destruct(IHn _ _ _ _ _ hh)as[ps[body[indices[hp[hi he]]]]].
    exists(EFVar dep e1::ps),body,indices;split;[cbn[openPisAtFvars];rewrite hp;reflexivity|].
    split;[replace(dep+S n)with(S dep+n)by lia;exact hi|cbn[List.app];congruence].
Qed.
Lemma strip_append:forall n e ps body,InductiveBlocks.stripPis n e=Some(ps,body)->forall k fs leaf,
  InductiveBlocks.stripPis k body=Some(fs,leaf)->InductiveBlocks.stripPis(n+k)e=Some(ps++fs,leaf).
Proof.
  induction n;intros e ps body hp k fs leaf hf.
  - cbn[InductiveBlocks.stripPis]in hp;inversion hp;subst;exact hf.
  - destruct e;cbn[InductiveBlocks.stripPis]in hp;try discriminate;
      destruct(InductiveBlocks.stripPis n e2)as[[qs rest]|]eqn:hh;try discriminate;inversion hp;subst ps rest.
    cbn[Nat.add InductiveBlocks.stripPis];rewrite(IHn _ _ _ hh _ _ _ hf);reflexivity.
Qed.
Lemma strip_mkPis:forall fs leaf,InductiveBlocks.stripPis(length fs)(InductiveBlocks.mkPis fs leaf)=Some(fs,leaf).
Proof. induction fs;intros;[reflexivity|cbn[length InductiveBlocks.mkPis InductiveBlocks.stripPis];rewrite IHfs;reflexivity]. Qed.
Theorem domains:forall np ni e fvs leaf ps body fs tail,
  hasFvar e=false->bvarBound e=0->openPisAtFvars(np+ni)e 0=Some(fvs,leaf)->
  InductiveBlocks.stripPis np e=Some(ps,body)->InductiveBlocks.stripPis ni body=Some(fs,tail)->
  FlatTelescopeAccessibility.readFields np(map fvarTypeD(skipn np fvs))=fs.
Proof.
  intros np ni e fvs leaf ps body fs tail hc hb ho hp hi.
  assert(hscope:Scoped 0 e)by(split;[pose proof(FlatConstructorInstallation.hasFvar_range e hc);lia|exact hb]).
  destruct(split_open np e 0 ni fvs leaf ho)as[params[opened[indices[hparams[hindices he]]]]].
  assert(hlen:length params=np)by(exact(proj1(openPisAtFvars_vars _ _ _ _ _ hparams))).
  assert(hraw:FlatTelescopeAccessibility.readFields 0(map fvarTypeD fvs)=ps++fs).
  { rewrite(SpecializedTelescopeDomains.opened_domains _ _ _ _ _ ho hscope _ _(strip_append _ _ _ _ hp _ _ _ hi)),
      SpecializedTelescopeDomains.closeFields_no_free;[reflexivity|].
    apply(SpecializedTelescopeDomains.strip_scoped _ _ _ _ (strip_append _ _ _ _ hp _ _ _ hi));destruct hscope;lia. }
  assert(hps:FlatTelescopeAccessibility.readFields 0(map fvarTypeD params)=ps).
  { rewrite(SpecializedTelescopeDomains.opened_domains _ _ _ _ _ hparams hscope _ _ hp),SpecializedTelescopeDomains.closeFields_no_free;
      [reflexivity|apply(SpecializedTelescopeDomains.strip_scoped _ _ _ _ hp);destruct hscope;lia]. }
  rewrite he,map_app,OpenCanonicalContext.fields_append,length_map,hlen,hps in hraw.
  apply app_inv_head in hraw;rewrite he,skipn_app,hlen,Nat.sub_diag,skipn_all2 by lia;cbn[skipn List.app];exact hraw.
Qed.
End IndexOpening.
Print Assumptions IndexOpening.domains.
