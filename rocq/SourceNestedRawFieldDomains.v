(** The retained normalized payload fits the original raw field domains.
    This composes the executed crest replacements and positivity walk
    directly, without going through a generated recursor minor. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono FlatTeleAcc FieldWalkFacts
  FormerReplacementReading SpecializedTelescopeDomains SpecializedTelescopeReading
  NormalTelescopeDomains DeclaredFieldDomains ConstructorFieldDomains SourceClaims SourceFramedReading
  SourceNestedReading NestedPosDeriv NestedTelescopeInputs SourceNestedTypedDomains.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedRawFieldDomains.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono NestedPositivity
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
  forall pds body n fs leaf kinds nds rest trees,
  InductiveBlocks.stripPis(length ds)cty=Some(pds,body)->InductiveBlocks.stripPis n body=Some(fs,leaf)->
  PosD ops env ctx(tele prog dep n 0 crest kinds nds rest)trees->forall base,
  TypedReads cval env phi source
    (HoleMonotonicity.consList(map(fun a=>interp cval env phi source(readAt dep a))ds)base)
    (FlatTelescopeAccessibility.readFields dep nds)fs.
Proof.
  intros ops ctx prog hwh names us ds holes cty crest dep source hn happ hc hfree hbound hcrest htyped
    pds body n fs leaf kinds nds rest trees hp hf hd base.
  pose proof(SourceFramedReading.scope _ _(SourceNestedReading.at_frame env model phi source dep crest htyped))as hscope.
  destruct(DeclaredFieldDomains.crest cval env phi names us ds holes cty crest dep source hn happ hc hfree hbound
    pds body n fs leaf hp hf hcrest base)as[cfs[ctail[hcs hcanon]]].
  destruct(NestedTelescopeInputs.opened ops env ctx _ _ hd)as[vs[ho count]];rewrite Nat.add_0_r in ho.
  pose proof(SpecializedTelescopeDomains.opened_domains n crest dep vs rest ho hscope cfs ctail hcs)as hdomains.
  pose proof(SourceNestedTypedDomains.domains C M H env model phi ops ctx hwh _ _ hd)as typed.
  cbn[SourceNestedTypedDomains.Domains]in typed;rewrite Nat.add_0_r in typed.
  pose proof(typed vs rest ho source htyped)as hnorm.
  rewrite hdomains in hnorm.
  eapply ConstructorFieldDomains.typed_trans;[exact hnorm|].
  apply ConstructorFieldDomains.strong_typed,ConstructorFieldDomains.reads_sym;exact hcanon.
Qed.
End Fields.
End SourceNestedRawFieldDomains.
Print Assumptions SourceNestedRawFieldDomains.reading.
