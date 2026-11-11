(** The executed N2 guard transfers through actual parameter specialization
    to progressive agreement of the original index domains. It compares
    domains directly, without assuming injectivity of semantic Pi values. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive CoreBridge SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping HoleMono FlatPosMono NestedIndexReading TelescopeAgreement
  SpecializedTelescopeDomains SpecializedTelescopeReading.
Import ListNotations.
Unset Implicit Arguments.
Module TelescopeN2.
Import BlockInstallation BlockPositivity OpenTyping.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Module TD:=SpecializedTelescopeDomains.
Module TR:=SpecializedTelescopeReading.
Lemma close_pis:forall fs leaf d k,closeN d k(B.mkPis fs leaf)=
  B.mkPis(TD.closeFields d k fs)(closeN d(k+length fs)leaf).
Proof.
  induction fs;intros;[rewrite Nat.add_0_r;reflexivity|].
  cbn[B.mkPis closeN TD.closeFields length];rewrite IHfs;replace(k+S(length fs))with(S k+length fs)by lia;reflexivity.
Qed.
Lemma pis_inj:forall fs gs s t,B.mkPis fs(ESort s)=B.mkPis gs(ESort t)->fs=gs /\s=t.
Proof.
  induction fs;intros[|g gs]s t equal;cbn[B.mkPis]in equal;try discriminate;
    [inversion equal;auto|].
  injection equal as head rest;subst g;destruct(IHfs gs s t rest)as[-> ->];auto.
Qed.
Theorem checked_fields:forall ctx hi key ni ty d gs s,
  nestInstType ctx hi key=ret(ni,ty)->fvarRange ty<=d->bvarBound ty=0->
  B.stripPis ni ty=Some(gs,ESort s)->
  TelescopeAgreement.NoHoles(HM.closedHoles d(ctxNumParams ctx)hi)(TD.closeFields d 0 gs).
Proof.
  intros ctx hi key ni ty d gs s run scope bound strip.
  destruct(NestedIndexReading.checked ctx hi key ni ty d run scope bound)as[fs[t[shape[holes len]]]].
  destruct(B.stripPis_rebuild _ _ _ _ strip)as[arity rebuild].
  unfold readAt in shape;rewrite <-rebuild,close_pis in shape;cbn[closeN]in shape.
  destruct(pis_inj _ _ _ _ shape)as[equal sort];rewrite equal;exact holes.
Qed.
Section Agreement.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem transfer:forall fs gs source source' target target',
  TR.Reads cval env phi source target fs gs->TR.Reads cval env phi source' target' fs gs->
  TelescopeAgreement.Equal C M H cval env phi target target' gs->
  TelescopeAgreement.Equal C M H cval env phi source source' fs.
Proof.
  induction fs;intros[|g gs]source source' target target' left right equal;try contradiction;[exact I|].
  destruct left as[hl left],right as[hr right],equal as[he equal];split;[unfold ST in *;congruence|].
  intro x;exact(IHfs gs _ _ _ _(left x)(right x)(equal x)).
Qed.
Theorem specialized:forall ctx hi key ni ty args e pds body fs leaf gs s d,
  args=keyArgs key->nestInstType ctx hi key=ret(ni,ty)->
  (forall a,In a args->FlatPositivityMono.Scoped d a)->FlatPositivityMono.Scoped d e->
  B.stripPis(length args)e=Some(pds,body)->B.stripPis ni body=Some(fs,leaf)->
  instPisWith args e=Some ty->B.stripPis ni ty=Some(gs,ESort s)->
  fvarRange ty<=d->bvarBound ty=0->forall rho rho',
  HM.AgreeOff(HM.closedHoles d(ctxNumParams ctx)hi)rho rho'->
  TelescopeAgreement.Equal C M H cval env phi
    (HM.consList(map(fun a=>interp cval env phi rho(readAt d a))args)rho)
    (HM.consList(map(fun a=>interp cval env phi rho'(readAt d a))args)rho')
    (TD.closeFields d(length args)fs).
Proof.
  intros ctx hi key ni ty args e pds body fs leaf gs s d same run args_scoped e_scoped ps indices inst tail scope bound rho rho' agree.
  apply(transfer _ (TD.closeFields d 0 gs)_ _ rho rho').
  - exact(TR.specialized_read cval env phi args e ty pds body ni fs leaf gs(ESort s)d args_scoped e_scoped ps indices inst tail rho).
  - exact(TR.specialized_read cval env phi args e ty pds body ni fs leaf gs(ESort s)d args_scoped e_scoped ps indices inst tail rho').
  - apply(TelescopeAgreement.no_holes C M H cval env phi _ (HM.closedHoles d(ctxNumParams ctx)hi));
      [exact(checked_fields ctx hi key ni ty d gs s run scope bound tail)|exact agree].
Qed.
End Agreement.
End TelescopeN2.
Print Assumptions TelescopeN2.specialized.
