(** Domain-level reading of source parameter specialization and index
    opening. Equalities are established for each actual binder, avoiding
    any injectivity assumption for proof-irrelevant Pi types. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc FlatFieldTelescope ParameterReading CrestReading DeclaredCrestReading CtorReturn.
Import ListNotations.
Unset Implicit Arguments.
Module SpecializedTelescopeDomains.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono.
Fixpoint closeFields dep k fs:=match fs with []=>[]|f::fs=>closeN dep k f::closeFields dep(S k)fs end.
Fixpoint instFields a k fs:=match fs with []=>[]|f::fs=>instantiate1 f a k::instFields a(S k)fs end.
Fixpoint RawScoped dep k fs:Prop:=match fs with []=>True|f::fs=>(fvarRange f<=dep /\ bvarBound f<=k) /\ RawScoped dep(S k)fs end.
Lemma strip_scoped:forall n e fs leaf,InductiveBlocks.stripPis n e=Some(fs,leaf)->forall dep k,
  fvarRange e<=dep->bvarBound e<=k->RawScoped dep k fs.
Proof.
  induction n;intros e fs leaf hs dep k hf hb;cbn[InductiveBlocks.stripPis]in hs.
  - inversion hs;exact I.
  - destruct e;try discriminate;destruct(InductiveBlocks.stripPis n e2)as[[gs z]|]eqn:ht;try discriminate;inversion hs;subst.
    split;[split;simpl in *;lia|apply(IHn e2 gs leaf ht dep(S k));simpl in *;lia].
Qed.
Lemma strip_instantiate:forall n e fs leaf,InductiveBlocks.stripPis n e=Some(fs,leaf)->forall a k,
  InductiveBlocks.stripPis n(instantiate1 e a k)=Some(instFields a k fs,instantiate1 leaf a(k+n)).
Proof.
  induction n;intros e fs leaf hs a k;cbn[InductiveBlocks.stripPis]in hs.
  - inversion hs;subst;rewrite Nat.add_0_r;reflexivity.
  - destruct e;try discriminate;destruct(InductiveBlocks.stripPis n e2)as[[gs z]|]eqn:ht;try discriminate;inversion hs;subst.
    cbn[instantiate1 InductiveBlocks.stripPis instFields];rewrite(IHn e2 gs leaf ht a(S k));cbn[option_map];replace(S k+n)with(k+S n)by lia;reflexivity.
Qed.
Lemma close_open_fields:forall fs dep k ty,RawScoped dep(S k)fs->
  closeFields(S dep)k(instFields(EFVar dep ty)k fs)=closeFields dep(S k)fs.
Proof.
  induction fs;intros dep k ty hs;[reflexivity|destruct hs as[[hf hb]hs];cbn[instFields closeFields];rewrite closeN_open_binder by assumption;
    rewrite IHfs by exact hs;reflexivity].
Qed.
Theorem opened_domains:forall n e dep fvs leaf,openPisAtFvars n e dep=Some(fvs,leaf)->Scoped dep e->forall fs tail,
  InductiveBlocks.stripPis n e=Some(fs,tail)->FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs)=closeFields dep 0 fs.
Proof.
  induction n;intros e dep fvs leaf ho hs fs tail ht;cbn[openPisAtFvars]in ho;cbn[InductiveBlocks.stripPis]in ht.
  - inversion ho;inversion ht;reflexivity.
  - destruct e;try discriminate;destruct(openPisAtFvars n(instantiate1 e2(EFVar dep e1)0)(S dep))as[[vs z]|]eqn:hop;try discriminate.
    destruct(InductiveBlocks.stripPis n e2)as[[gs z']|]eqn:htp;try discriminate;inversion ho;inversion ht;subst.
    cbn[map fvarTypeD FlatTelescopeAccessibility.readFields closeFields].
    rewrite(IHn _ _ _ _ hop(scoped_open_body dep e1 e2 hs)_ _(strip_instantiate n e2 gs tail htp(EFVar dep e1)0)).
    rewrite close_open_fields;[reflexivity|apply(strip_scoped n e2 gs tail htp dep 1);destruct hs;simpl in *;lia].
Qed.
Lemma push_consList:forall V(xs:list V)x rho,HoleMonotonicity.consList(xs++[x])rho=push x(HoleMonotonicity.consList xs rho).
Proof. intros;rewrite <-FlatFieldTelescope.consList_append;reflexivity. Qed.
Theorem specialized_strip:forall args e result pds body n fs leaf,
  InductiveBlocks.stripPis(length args)e=Some(pds,body)->InductiveBlocks.stripPis n body=Some(fs,leaf)->
  instPisWith args e=Some result->exists gs tail,InductiveBlocks.stripPis n result=Some(gs,tail).
Proof.
  induction args as[|a args ih];intros e result pds body n fs leaf hp hf hr;cbn[instPisWith]in hr;cbn[length InductiveBlocks.stripPis]in hp.
  - inversion hp;inversion hr;subst;exists fs,leaf;exact hf.
  - destruct e;try discriminate;destruct(InductiveBlocks.stripPis(length args)e2)as[[ps b]|]eqn:hs;try discriminate;inversion hp;subst.
    apply(ih(instantiate1 e2 a 0)result(instFields a 0 ps)(instantiate1 body a(length args))n
      (instFields a(length args)fs)(instantiate1 leaf a(length args+n))).
    + exact(strip_instantiate(length args)e2 ps body hs a 0).
    + exact(strip_instantiate n body fs leaf hf a(length args)).
    + exact hr.
Qed.
Lemma closeFields_no_free:forall fs dep k,RawScoped 0 k fs->closeFields dep k fs=fs.
Proof.
  induction fs;intros dep k hs;[reflexivity|destruct hs as[[hf hb]hs];cbn[closeFields];rewrite DeclaredConstructorReading.closeN_no_free by lia;
    rewrite IHfs by exact hs;reflexivity].
Qed.
Section Fit.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem inst_fields_fit:forall fs dep k a,RawScoped dep(S k)fs->bvarBound a=0->forall prior rho,length prior=k->forall xs,
  (HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList prior rho)(closeFields dep k(instFields a k fs))xs<->
   HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList prior(push(interp cval env phi rho(readAt dep a))rho))(closeFields dep(S k)fs)xs).
Proof.
  induction fs as[|f fs ih];intros dep k a hs ha prior rho hp[|x xs];cbn[instFields closeFields HoleMonotonicity.SpineFit];try tauto.
  destruct hs as[[hff hfb]hfs].
  pose proof(ParameterTelescopeReading.instantiate_under_spine cval env phi f a dep prior rho hff ltac:(rewrite hp;exact hfb)ha)as he.
  rewrite hp in he;rewrite he;apply and_iff_compat_l.
  rewrite <-(push_consList V prior x rho),<-(push_consList V prior x(push(interp cval env phi rho(readAt dep a))rho)).
  apply(ih dep(S k)a hfs ha(prior++[x])rho);rewrite length_app;cbn[length];lia.
Qed.
Theorem specialized_fit:forall args e result pds body n fs leaf gs tail dep,
  (forall a,In a args->Scoped dep a)->Scoped dep e->
  InductiveBlocks.stripPis(length args)e=Some(pds,body)->InductiveBlocks.stripPis n body=Some(fs,leaf)->
  instPisWith args e=Some result->InductiveBlocks.stripPis n result=Some(gs,tail)->forall rho xs,
  (HoleMonotonicity.SpineFit cval env phi rho(closeFields dep 0 gs)xs<->
   HoleMonotonicity.SpineFit cval env phi
     (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho(readAt dep a))args)rho)(closeFields dep(length args)fs)xs).
Proof.
  induction args as[|a args ih];intros e result pds body n fs leaf gs tail dep ha he hp hf hr hg rho xs;
    cbn[instPisWith]in hr;cbn[length InductiveBlocks.stripPis]in hp.
  - inversion hp;inversion hr;subst;rewrite hf in hg;inversion hg;subst;reflexivity.
  - destruct e;try discriminate;destruct(InductiveBlocks.stripPis(length args)e2)as[[ps b]|]eqn:hs;try discriminate;inversion hp;subst.
    assert(he':Scoped dep(instantiate1 e2 a 0)).
    { split.
      - apply fvarRange_instantiate1_bound;[destruct he;simpl in *;lia|exact(proj1(ha a(or_introl eq_refl)))].
      - pose proof(bvarBound_instantiate1 e2 a 0(proj2(ha a(or_introl eq_refl)))ltac:(destruct he;simpl in *;lia));lia. }
    rewrite(ih(instantiate1 e2 a 0)result(instFields a 0 ps)(instantiate1 body a(length args))n
      (instFields a(length args)fs)(instantiate1 leaf a(length args+n))gs tail dep
      ltac:(intros b hb;apply ha;right;exact hb)he'(strip_instantiate(length args)e2 ps body hs a 0)
      (strip_instantiate n body fs leaf hf a(length args))hr hg rho xs).
    cbn[length map HoleMonotonicity.consList].
    apply(inst_fields_fit fs dep(length args)a).
    + destruct(ParameterTelescopeReading.stripPis_bounds(length args)e2 ps body hs dep 1
        ltac:(destruct he;simpl in *;lia)ltac:(destruct he;simpl in *;lia))as[hb1 hb2].
      apply(strip_scoped n body fs leaf hf);[exact hb1|lia].
    + exact(proj2(ha a(or_introl eq_refl))).
    + rewrite length_map;reflexivity.
Qed.
Theorem specialized_open_fit:forall args e result pds body n fs leaf dep fvs opened,
  (forall a,In a args->Scoped dep a)->Scoped dep e->
  InductiveBlocks.stripPis(length args)e=Some(pds,body)->InductiveBlocks.stripPis n body=Some(fs,leaf)->
  instPisWith args e=Some result->openPisAtFvars n result dep=Some(fvs,opened)->forall rho xs,
  (HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))xs<->
   HoleMonotonicity.SpineFit cval env phi
     (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho(readAt dep a))args)rho)(closeFields dep(length args)fs)xs).
Proof.
  intros args e result pds body n fs leaf dep fvs opened ha he hp hf hr ho rho xs.
  destruct(specialized_strip args e result pds body n fs leaf hp hf hr)as[gs[tail hg]].
  assert(hres:Scoped dep result).
  { exact(ConstructorCrestReading.instPisWith_scoped args e result dep ha(proj1 he)(proj2 he)hr). }
  rewrite(opened_domains n result dep fvs opened ho hres gs tail hg).
  exact(specialized_fit args e result pds body n fs leaf gs tail dep ha he hp hf hr hg rho xs).
Qed.
Theorem bounded_fit_base:forall fs k,RawScoped 0 k fs->forall prior rho rho',length prior=k->forall xs,
  (HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList prior rho)fs xs<->
   HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList prior rho')fs xs).
Proof.
  induction fs as[|f fs ih];intros k hs prior rho rho' hp[|x xs];cbn[HoleMonotonicity.SpineFit];try tauto.
  destruct hs as[[hf hb]hfs].
  assert(he:interp cval env phi(HoleMonotonicity.consList prior rho)f=interp cval env phi(HoleMonotonicity.consList prior rho')f).
  { apply(DeclaredConstructorReading.interp_range_ext cval env phi f k hb);intros i hi;apply ConstructorReturnReading.consList_low;lia. }
  rewrite he;apply and_iff_compat_l;rewrite <-(push_consList V prior x rho),<-(push_consList V prior x rho').
  apply(ih(S k)hfs(prior++[x])rho rho');rewrite length_app;cbn[length];lia.
Qed.
Theorem closed_specialized_fit:forall args e result pds body n fs leaf dep fvs opened,
  (forall a,In a args->Scoped dep a)->fvarRange e=0->bvarBound e=0->
  InductiveBlocks.stripPis(length args)e=Some(pds,body)->InductiveBlocks.stripPis n body=Some(fs,leaf)->
  instPisWith args e=Some result->openPisAtFvars n result dep=Some(fvs,opened)->forall rho base xs,
  (HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))xs<->
   HoleMonotonicity.SpineFit cval env phi
     (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho(readAt dep a))args)base)fs xs).
Proof.
  intros args e result pds body n fs leaf dep fvs opened ha hfree hbound hp hf hr ho rho base xs.
  destruct(ParameterTelescopeReading.stripPis_bounds(length args)e pds body hp 0 0 ltac:(lia)ltac:(lia))as[hbf hbb].
  assert(hfs:RawScoped 0(length args)fs)by(apply(strip_scoped n body fs leaf hf);lia).
  rewrite(specialized_open_fit args e result pds body n fs leaf dep fvs opened ha ltac:(split;lia)hp hf hr ho rho xs),closeFields_no_free by exact hfs.
  apply(bounded_fit_base fs(length args)hfs);rewrite length_map;reflexivity.
Qed.
End Fit.
End SpecializedTelescopeDomains.
Print Assumptions SpecializedTelescopeDomains.opened_domains.
Print Assumptions SpecializedTelescopeDomains.inst_fields_fit.
Print Assumptions SpecializedTelescopeDomains.specialized_open_fit.
Print Assumptions SpecializedTelescopeDomains.closed_specialized_fit.
