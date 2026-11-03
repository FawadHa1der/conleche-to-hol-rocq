(** Actual declared constructor fields and checked retained fields agree
    along their dependent argument telescope. Parameter specialization,
    both crest replacements and each positivity normalization are composed
    explicitly; no whole-constructor type injectivity is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  OpenTyping FlatPosMono HoleMono FlatTeleAcc FieldWalkFacts FormerReplacementReading ClassCtorFacts
  SpecializedTelescopeDomains SpecializedTelescopeReading NormalTelescopeDomains DeclaredFieldDomains.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorFieldDomains.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono ConstructorFieldWalk
  SpecializedTelescopeDomains SpecializedTelescopeReading NormalTelescopeDomains.
Section Relations.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma reads_sym:forall fs gs source target,Reads cval env phi source target fs gs->Reads cval env phi target source gs fs.
Proof.
  induction fs;intros[|g gs]source target hr;try contradiction;[exact I|destruct hr as[he hr];split;[symmetry;exact he|intro x;apply IHfs;apply hr]].
Qed.
Lemma strong_typed:forall fs gs source target,Reads cval env phi source target fs gs->TypedReads cval env phi source target fs gs.
Proof.
  induction fs;intros[|g gs]source target hr;try contradiction;[exact I|destruct hr as[he hr];split;[exact he|intros x hx;apply IHfs;apply hr]].
Qed.
Lemma typed_trans:forall fs gs hs source middle target,
  TypedReads cval env phi source middle fs gs->TypedReads cval env phi middle target gs hs->TypedReads cval env phi source target fs hs.
Proof.
  induction fs;intros[|g gs][|h hs]source middle target h1 h2;try contradiction;[exact I|].
  destruct h1 as[he1 h1];destruct h2 as[he2 h2];split;[congruence|intros x hx;apply(IHfs gs hs _ _ _ (h1 x hx));apply h2;rewrite he1;exact hx].
Qed.
End Relations.
Lemma own_declared:forall ops env p tys rd ms c ca x m,
  classCtorOf ops env p tys rd ms c ca=ret x->majorMember(nth c ms defaultMajor)=Some m->
  instPisWith(majorArgs(nth c ms defaultMajor))(cv_type(fst ca))=Some(ctorDeclared x) /\ ctorNumFields x=snd ca.
Proof.
  intros ops env p tys rd ms c ca x m hc hm.
  destruct(ClassCtorFacts.classCtorOf_read _ _ _ _ _ _ _ _ _ hc)as[e0[pos[ihs[fvs[tail[ks[tyd hread]]]]]]].
  destruct hread as[he[hname[hminor[hold[hks[hagree[hdecl hx]]]]]]];subst x;cbn[ctorDeclared ctorNumFields].
  unfold targetCtorAt in hdecl;rewrite hm in hdecl;split;[exact hdecl|reflexivity].
Qed.
Section Fields.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem declared_domains:forall ops ctx prog,WhnfTypeReading cval env phi ops->
  forall names us ds holes cty crest dep source,
  length names=length holes->FormerReplacementReading.FormerApplications cval env phi names us ds holes dep source->
  (forall h,In h(ds++holes)->bvarBound h=0)->fvarRange cty=0->bvarBound cty=0->
  nestCrest names us ds holes cty=Some crest->Scoped dep crest->TypeAt cval env phi source dep crest->
  forall pds body n fs leaf kinds ads nds rest,
  InductiveBlocks.stripPis(length ds)cty=Some(pds,body)->InductiveBlocks.stripPis n body=Some(fs,leaf)->
  FieldsD ops env ctx prog n dep crest kinds ads nds rest->
  forall args declared dt target fvs opened,
  length args=length ds->(forall a,In a args->Scoped dt a)->
  instPisWith args cty=Some declared->openPisAtFvars n declared dt=Some(fvs,opened)->
  map(fun a=>interp cval env phi target(readAt dt a))args=map(fun a=>interp cval env phi source(readAt dep a))ds->
  TypedReads cval env phi source target(FlatTelescopeAccessibility.readFields dep nds)
    (FlatTelescopeAccessibility.readFields dt(map fvarTypeD fvs)).
Proof.
  intros ops ctx prog hwh names us ds holes cty crest dep source hn happ hc hfree hbound hcrest hscope htyped
    pds body n fs leaf kinds ads nds rest hp hf hd args declared dt target fvs opened hlen hargs hdecl hopen hparams.
  destruct(DeclaredFieldDomains.crest cval env phi names us ds holes cty crest dep source hn happ hc hfree hbound
    pds body n fs leaf hp hf hcrest source)as[cfs[ctail[hcs hcanon]]].
  destruct(fieldsD_opened ops env ctx prog n dep crest kinds ads nds rest hd)as[vs[ho hvs]].
  pose proof(SpecializedTelescopeDomains.opened_domains n crest dep vs rest ho hscope cfs ctail hcs)as hdomains.
  rewrite hvs in hdomains.
  pose proof(fieldsD_domains C M H cval env phi ops ctx prog hwh n dep crest kinds ads nds rest hd hscope source htyped)as hnorm.
  rewrite hdomains in hnorm.
  pose proof(closed_specialized_read cval env phi args cty declared pds body n fs leaf dt fvs opened
    hargs hfree hbound ltac:(rewrite hlen;exact hp)hf hdecl hopen target source)as htarget.
  rewrite hparams in htarget.
  eapply typed_trans;[exact hnorm|];eapply typed_trans;[|apply strong_typed;exact htarget].
  apply strong_typed;apply reads_sym;exact hcanon.
Qed.
End Fields.
End ConstructorFieldDomains.
Print Assumptions ConstructorFieldDomains.declared_domains.
