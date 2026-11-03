(** The actual generated constructor residue and the retained positivity
    residue have exactly the same semantic index vector. Both are proved
    equal to the original stored declaration's index expressions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping FlatPosMono HoleMono FieldWalkFacts NormalTelescopeDomains FormerReplacementReading
  ParameterResultReading CrestResultReading.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorResultAgreement.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono ConstructorFieldWalk.
Section Results.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem indices:forall ops ctx prog names us ds holes cty crest dep source nf c m ty fs body kinds ads nds rest,
  length names=length holes->FormerReplacementReading.FormerApplications cval env phi names us ds holes dep source->
  (forall h,In h(ds++holes)->bvarBound h=0)->fvarRange cty=0->bvarBound cty=0->
  InductiveBlocks.findNameIdx names c=Some m->nth_error holes m=Some(EFVar(length ds+m)ty)->
  InductiveBlocks.stripPis(length ds+nf)cty=Some(fs,body)->getAppFn body=EConst c us->
  firstn(length ds)(getAppArgs body)=structPsAt nf(length ds)->nestCrest names us ds holes cty=Some crest->
  Scoped dep crest->FieldsD ops env ctx prog nf dep crest kinds ads nds rest->
  forall args declared dt target fvs opened,
  length args=length ds->(forall a,In a args->Scoped dt a)->
  instPisWith args cty=Some declared->openPisAtFvars nf declared dt=Some(fvs,opened)->
  map(fun a=>interp cval env phi target(readAt dt a))args=map(fun a=>interp cval env phi source(readAt dep a))ds->
  forall xs,length xs=nf->
  map(fun a=>interp cval env phi(HoleMonotonicity.consList xs target)(readAt(dt+nf)a))(skipn(length ds)(getAppArgs opened))=
  map(fun a=>interp cval env phi(HoleMonotonicity.consList xs source)(readAt(dep+nf)a))(getAppArgs rest).
Proof.
  intros ops ctx prog names us ds holes cty crest dep source nf c m ty fs body kinds ads nds rest
    hl happ hc hfree hbound hm hhole ht hh hp hr hs hd args declared dt target fvs opened hlen hargs hdecl hopen hparams xs hx.
  pose proof(ParameterResultReading.declared_indices cval env phi args cty declared nf fs body dt fvs opened c us
    hargs hfree hbound ltac:(rewrite hlen;exact ht)hh hdecl hopen xs target source hx)as htarget.
  rewrite hlen,hparams in htarget;rewrite htarget.
  destruct(NormalTelescopeDomains.fieldsD_opened ops env ctx prog nf dep crest kinds ads nds rest hd)as[vs ho].
  symmetry;exact(CrestResultReading.opened_indices cval env phi names us ds holes cty crest dep source nf c m ty fs body vs rest
    hl happ hc hfree hbound hm hhole ht hh hp hr hs(proj1 ho)xs source hx).
Qed.
End Results.
End ConstructorResultAgreement.
Print Assumptions ConstructorResultAgreement.indices.
