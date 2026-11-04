(** Actual declared constructor fields and checked retained fields agree
    along their dependent argument telescope. Parameter specialization,
    both crest replacements and each positivity normalization are composed
    explicitly; no whole-constructor type injectivity is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  OpenTyping FlatPosMono HoleMono FlatTeleAcc FieldWalkFacts FormerReplacementReading ClassCtorFacts
  SpecializedTelescopeDomains SpecializedTelescopeReading NormalTelescopeDomains DeclaredFieldDomains ConstructorFieldDomains SourceClaims SourceFramedReading SourceFlatReading SourceTelescopeDomains.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructorDomains.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono ConstructorFieldWalk
  SpecializedTelescopeDomains SpecializedTelescopeReading NormalTelescopeDomains.
Import ConstructorFieldDomains.
Section Fields.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat).
Local Abbreviation cval:=(em_cval model).
Theorem declared_domains:forall ops ctx prog,(forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf)->
  forall names us ds holes cty crest dep source,
  length names=length holes->FormerReplacementReading.FormerApplications cval env phi names us ds holes dep source->
  (forall h,In h(ds++holes)->bvarBound h=0)->fvarRange cty=0->bvarBound cty=0->
  nestCrest names us ds holes cty=Some crest->SourceFramedReading.At env model phi source dep crest->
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
  intros ops ctx prog hwh names us ds holes cty crest dep source hn happ hc hfree hbound hcrest htyped
    pds body n fs leaf kinds ads nds rest hp hf hd args declared dt target fvs opened hlen hargs hdecl hopen hparams.
  pose proof(SourceFramedReading.scope _ _(SourceFlatReading.at_frame env model phi source dep crest htyped))as hscope.
  destruct(DeclaredFieldDomains.crest cval env phi names us ds holes cty crest dep source hn happ hc hfree hbound
    pds body n fs leaf hp hf hcrest source)as[cfs[ctail[hcs hcanon]]].
  destruct(fieldsD_opened ops env ctx prog n dep crest kinds ads nds rest hd)as[vs[ho hvs]].
  pose proof(SpecializedTelescopeDomains.opened_domains n crest dep vs rest ho hscope cfs ctail hcs)as hdomains.
  rewrite hvs in hdomains.
  pose proof(SourceTelescopeDomains.domains C M H env model phi ops hwh ctx prog n dep crest kinds ads nds rest hd source htyped)as hnorm.
  rewrite hdomains in hnorm.
  pose proof(closed_specialized_read cval env phi args cty declared pds body n fs leaf dt fvs opened
    hargs hfree hbound ltac:(rewrite hlen;exact hp)hf hdecl hopen target source)as htarget.
  rewrite hparams in htarget.
  eapply typed_trans;[exact hnorm|];eapply typed_trans;[|apply strong_typed;exact htarget].
  apply strong_typed;apply reads_sym;exact hcanon.
Qed.
End Fields.
End SourceConstructorDomains.
Print Assumptions SourceConstructorDomains.declared_domains.
