(** Parameter specialization preserves every index domain's reading.
    This stronger statement transports dependent Pi types and functions;
    equality of whole telescope membership alone would be insufficient. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FlatFieldTelescope ParameterReading CrestReading DeclaredCrestReading CtorReturn
  SpecializedTelescopeDomains RecursiveHypothesis.
Import ListNotations.
Unset Implicit Arguments.
Module SpecializedTelescopeReading.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono SpecializedTelescopeDomains.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Fixpoint Reads source target fs gs:Prop:=match fs,gs with
  |[],[]=>True
  |a::fs,b::gs=>interp cval env phi target b=interp cval env phi source a /\
    forall x,Reads(push x source)(push x target)fs gs
  |_,_=>False end.
Lemma reads_refl:forall fs rho,Reads rho rho fs fs.
Proof. induction fs;intros;[exact I|split;[reflexivity|intro;apply IHfs]]. Qed.
Lemma reads_trans:forall fs gs hs source middle target,
  Reads source middle fs gs->Reads middle target gs hs->Reads source target fs hs.
Proof.
  induction fs;intros[|g gs][|h hs]source middle target h1 h2;try contradiction;[exact I|].
  destruct h1 as[he1 h1];destruct h2 as[he2 h2];split;[congruence|intro x;exact(IHfs gs hs _ _ _ (h1 x)(h2 x))].
Qed.
Theorem inst_fields_read:forall fs dep k a,RawScoped dep(S k)fs->bvarBound a=0->forall prior rho,length prior=k->
  Reads(HoleMonotonicity.consList prior(push(interp cval env phi rho(readAt dep a))rho))
    (HoleMonotonicity.consList prior rho)(closeFields dep(S k)fs)(closeFields dep k(instFields a k fs)).
Proof.
  induction fs as[|f fs ih];intros dep k a hs ha prior rho hp;[exact I|].
  destruct hs as[[hff hfb]hfs];cbn[instFields closeFields Reads];split.
  - pose proof(ParameterTelescopeReading.instantiate_under_spine cval env phi f a dep prior rho hff ltac:(rewrite hp;exact hfb)ha)as he.
    rewrite hp in he;exact he.
  - intro x;rewrite <-(push_consList V prior x rho),<-(push_consList V prior x(push(interp cval env phi rho(readAt dep a))rho)).
    apply(ih dep(S k)a hfs ha(prior++[x])rho);rewrite length_app;cbn[length];lia.
Qed.
Theorem specialized_read:forall args e result pds body n fs leaf gs tail dep,
  (forall a,In a args->Scoped dep a)->Scoped dep e->
  InductiveBlocks.stripPis(length args)e=Some(pds,body)->InductiveBlocks.stripPis n body=Some(fs,leaf)->
  instPisWith args e=Some result->InductiveBlocks.stripPis n result=Some(gs,tail)->forall rho,
  Reads(HoleMonotonicity.consList(map(fun a=>interp cval env phi rho(readAt dep a))args)rho)rho
    (closeFields dep(length args)fs)(closeFields dep 0 gs).
Proof.
  induction args as[|a args ih];intros e result pds body n fs leaf gs tail dep ha he hp hf hr hg rho;
    cbn[instPisWith]in hr;cbn[length InductiveBlocks.stripPis]in hp.
  - inversion hp;inversion hr;subst;rewrite hf in hg;inversion hg;subst;apply reads_refl.
  - destruct e;try discriminate;destruct(InductiveBlocks.stripPis(length args)e2)as[[ps b]|]eqn:hs;try discriminate;inversion hp;subst.
    assert(he':Scoped dep(instantiate1 e2 a 0)).
    { split.
      - apply fvarRange_instantiate1_bound;[destruct he;simpl in *;lia|exact(proj1(ha a(or_introl eq_refl)))].
      - pose proof(bvarBound_instantiate1 e2 a 0(proj2(ha a(or_introl eq_refl)))ltac:(destruct he;simpl in *;lia));lia. }
    pose proof(ih(instantiate1 e2 a 0)result(instFields a 0 ps)(instantiate1 body a(length args))n
      (instFields a(length args)fs)(instantiate1 leaf a(length args+n))gs tail dep
      ltac:(intros b hb;apply ha;right;exact hb)he'(strip_instantiate(length args)e2 ps body hs a 0)
      (strip_instantiate n body fs leaf hf a(length args))hr hg rho)as hi.
    cbn[length map HoleMonotonicity.consList];eapply reads_trans;[|exact hi].
    apply(inst_fields_read fs dep(length args)a).
    + destruct(ParameterTelescopeReading.stripPis_bounds(length args)e2 ps body hs dep 1
        ltac:(destruct he;simpl in *;lia)ltac:(destruct he;simpl in *;lia))as[hb1 hb2].
      apply(strip_scoped n body fs leaf hf);[exact hb1|lia].
    + exact(proj2(ha a(or_introl eq_refl))).
    + rewrite length_map;reflexivity.
Qed.
Theorem bounded_read_base:forall fs k,RawScoped 0 k fs->forall prior rho rho',length prior=k->
  Reads(HoleMonotonicity.consList prior rho)(HoleMonotonicity.consList prior rho')fs fs.
Proof.
  induction fs as[|f fs ih];intros k hs prior rho rho' hp;[exact I|].
  destruct hs as[[hf hb]hfs];split.
  - apply(DeclaredConstructorReading.interp_range_ext cval env phi f k hb);intros i hi;apply ConstructorReturnReading.consList_low;lia.
  - intro x;rewrite <-(push_consList V prior x rho),<-(push_consList V prior x rho').
    apply(ih(S k)hfs(prior++[x])rho rho');rewrite length_app;cbn[length];lia.
Qed.
Theorem closed_specialized_read:forall args e result pds body n fs leaf dep fvs opened,
  (forall a,In a args->Scoped dep a)->fvarRange e=0->bvarBound e=0->
  InductiveBlocks.stripPis(length args)e=Some(pds,body)->InductiveBlocks.stripPis n body=Some(fs,leaf)->
  instPisWith args e=Some result->openPisAtFvars n result dep=Some(fvs,opened)->forall rho base,
  Reads(HoleMonotonicity.consList(map(fun a=>interp cval env phi rho(readAt dep a))args)base)rho
    fs(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs)).
Proof.
  intros args e result pds body n fs leaf dep fvs opened ha hfree hbound hp hf hr ho rho base.
  destruct(specialized_strip args e result pds body n fs leaf hp hf hr)as[gs[tail hg]].
  assert(hres:Scoped dep result).
  { exact(ConstructorCrestReading.instPisWith_scoped args e result dep ha ltac:(lia)hbound hr). }
  rewrite(opened_domains n result dep fvs opened ho hres gs tail hg).
  pose proof(specialized_read args e result pds body n fs leaf gs tail dep ha ltac:(split;lia)hp hf hr hg rho)as hs.
  destruct(ParameterTelescopeReading.stripPis_bounds(length args)e pds body hp 0 0 ltac:(lia)ltac:(lia))as[hbf hbb].
  assert(hfs:RawScoped 0(length args)fs)by(apply(strip_scoped n body fs leaf hf);lia).
  rewrite closeFields_no_free in hs by exact hfs.
  eapply reads_trans;[|exact hs];apply(bounded_read_base fs(length args)hfs);rewrite length_map;reflexivity.
Qed.
End Reading.
Section Types.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem types:forall fs gs source target,Reads cval env phi source target fs gs->forall g h,
  (forall xs,HoleMonotonicity.SpineFit cval env phi source fs xs->h xs=g xs)->
  RecursiveHypothesis.piArgs C M H cval env phi target gs h=RecursiveHypothesis.piArgs C M H cval env phi source fs g.
Proof.
  induction fs;intros[|b gs]source target hr g h he;try contradiction;[exact(he[]I)|].
  destruct hr as[hd hr];cbn[RecursiveHypothesis.piArgs];unfold ST in hd;rewrite hd;apply piV_congr;intros x hx.
  apply(IHfs gs(push x source)(push x target)(hr x));intros xs hxs;apply(he(x::xs));split;assumption.
Qed.
End Types.
End SpecializedTelescopeReading.
Print Assumptions SpecializedTelescopeReading.closed_specialized_read.
Print Assumptions SpecializedTelescopeReading.types.
