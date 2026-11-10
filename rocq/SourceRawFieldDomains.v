(** The retained normalized payload fits the original raw field domains.
    This composes the executed crest replacements and positivity walk
    directly, without going through a generated recursor minor. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono FlatTeleAcc FieldWalkFacts
  FormerReplacementReading SpecializedTelescopeDomains SpecializedTelescopeReading
  NormalTelescopeDomains DeclaredFieldDomains ConstructorFieldDomains SourceClaims SourceFramedReading
  SourceFlatReading SourceTelescopeDomains.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRawFieldDomains.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono ConstructorFieldWalk
  SpecializedTelescopeDomains SpecializedTelescopeReading NormalTelescopeDomains.
Section Fields.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat).
Local Abbreviation cval:=(em_cval model).
Theorem reading:forall ops ctx prog,
  (forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf)->
  forall names us ds holes cty crest dep source,
  length names=length holes->FormerReplacementReading.FormerApplications cval env phi names us ds holes dep source->
  (forall h,In h(ds++holes)->bvarBound h=0)->fvarRange cty=0->bvarBound cty=0->
  nestCrest names us ds holes cty=Some crest->SourceFramedReading.At env model phi source dep crest->
  forall pds body n fs leaf kinds ads nds rest,
  InductiveBlocks.stripPis(length ds)cty=Some(pds,body)->InductiveBlocks.stripPis n body=Some(fs,leaf)->
  FieldsD ops env ctx prog n dep crest kinds ads nds rest->forall base,
  TypedReads cval env phi source
    (HoleMonotonicity.consList(map(fun a=>interp cval env phi source(readAt dep a))ds)base)
    (FlatTelescopeAccessibility.readFields dep nds)fs.
Proof.
  intros ops ctx prog hwh names us ds holes cty crest dep source hn happ hc hfree hbound hcrest htyped
    pds body n fs leaf kinds ads nds rest hp hf hd base.
  pose proof(SourceFramedReading.scope _ _(SourceFlatReading.at_frame env model phi source dep crest htyped))as hscope.
  destruct(DeclaredFieldDomains.crest cval env phi names us ds holes cty crest dep source hn happ hc hfree hbound
    pds body n fs leaf hp hf hcrest base)as[cfs[ctail[hcs hcanon]]].
  destruct(fieldsD_opened ops env ctx prog n dep crest kinds ads nds rest hd)as[vs[ho hvs]].
  pose proof(SpecializedTelescopeDomains.opened_domains n crest dep vs rest ho hscope cfs ctail hcs)as hdomains.
  rewrite hvs in hdomains.
  pose proof(SourceTelescopeDomains.domains C M H env model phi ops hwh ctx prog n dep crest kinds ads nds rest hd source htyped)as hnorm.
  rewrite hdomains in hnorm.
  eapply ConstructorFieldDomains.typed_trans;[exact hnorm|].
  apply ConstructorFieldDomains.strong_typed,ConstructorFieldDomains.reads_sym;exact hcanon.
Qed.
End Fields.
End SourceRawFieldDomains.
Print Assumptions SourceRawFieldDomains.reading.
