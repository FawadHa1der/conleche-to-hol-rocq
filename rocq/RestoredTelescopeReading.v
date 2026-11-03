(** Domain-by-domain interpretation of the source generator's reopened
    retained telescope. The positivity frame and recursor-prefix frame may
    have different depths. Every domain equality follows from the actual
    substitution, independently of proof-irrelevant Pi collapse. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity BlockRecursor
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc U4Slots FreeReplacementReading RestoredTelescopeSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module RestoredTelescopeReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono RestoredTelescopeSyntax.
Definition SafeImages ds dt f:=
  (forall i e,i<ds->f i=Some e->Scoped dt e) /\ (forall i,i<ds->f i=None->i<dt).
Fixpoint Openers dt xs:=match xs with []=>True|x::xs=>(exists ty,x=EFVar dt ty) /\ Openers(S dt)xs end.
Theorem openPisAtFvars_openers:forall n e dt xs leaf,openPisAtFvars n e dt=Some(xs,leaf)->Openers dt xs.
Proof.
  induction n;intros e dt xs leaf hr;cbn[openPisAtFvars]in hr.
  - inversion hr;exact I.
  - destruct e;try discriminate;destruct(openPisAtFvars n(instantiate1 e2(EFVar dt e1)0)(S dt))as[[vs rest]|]eqn:ho;
      try discriminate;inversion hr;subst;split;[exists e1;reflexivity|exact(IHn _ _ _ _ ho)].
Qed.
Lemma update_safe:forall ds dt f ty,SafeImages ds dt f->SafeImages(S ds)(S dt)(update f ds(EFVar dt ty)).
Proof.
  intros ds dt f ty[him hnone];split.
  - intros i e hi he;unfold update in he;destruct(i=?ds)eqn:hid.
    + inversion he;subst;split;cbn[fvarRange bvarBound];lia.
    + apply Nat.eqb_neq in hid;destruct(him i e ltac:(lia)he)as[hf hb];split;[lia|exact hb].
  - intros i hi he;unfold update in he;destruct(i=?ds)eqn:hid;[discriminate|].
    apply Nat.eqb_neq in hid;specialize(hnone i ltac:(lia)he);lia.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma old_push:forall e dt,Scoped dt e->forall v rho,
  interp cval env phi(push v rho)(readAt(S dt)e)=interp cval env phi rho(readAt dt e).
Proof.
  intros e dt[hf hb]v rho;unfold readAt;replace(S dt)with(dt+1)by lia;rewrite closeN_add by lia.
  apply interp_liftN_zero_push.
Qed.
Theorem image_law_step:forall f ds dt source target,
  SafeImages ds dt f->FreeVariableReplacementReading.FreeImageLaw cval env phi f ds dt source target->forall ty v,
  FreeVariableReplacementReading.FreeImageLaw cval env phi(update f ds(EFVar dt ty))(S ds)(S dt)(push v source)(push v target).
Proof.
  intros f ds dt source target[him hnone]hl ty v i hi;unfold update;destruct(i=?ds)eqn:hid.
  - apply Nat.eqb_eq in hid;subst i;cbn[readAt closeN interp];replace(0+(S dt-1-dt))with 0 by lia;
      replace(S ds-1-ds)with 0 by lia;reflexivity.
  - apply Nat.eqb_neq in hid;assert(his:i<ds)by lia;specialize(hl i his).
    replace(S ds-1-i)with(S(ds-1-i))by lia;cbn[push].
    destruct(f i)as[e|]eqn:he.
    + rewrite(old_push e dt(him i e his he)v target);exact hl.
    + assert(hit:i<dt)by(exact(hnone i his he));replace(S dt-1-i)with(S(dt-1-i))by lia;exact hl.
Qed.
Fixpoint DomainsRead ds dt source target fs ws:Prop:=match fs,ws with
  |[],[]=>True
  |a::fs,b::ws=>interp cval env phi target(readAt dt b)=interp cval env phi source(readAt ds a) /\
    forall v,DomainsRead(S ds)(S dt)(push v source)(push v target)fs ws
  |_,_=>False end.
Theorem restored_domains_read:forall fs ds dt f xs source target,
  ConstructorU4Slots.FieldsScoped ds fs->ClosedImages f->SafeImages ds dt f->
  FreeVariableReplacementReading.FreeImageLaw cval env phi f ds dt source target->
  length xs=length fs->Openers dt xs->DomainsRead ds dt source target fs(openedDomains f ds fs xs).
Proof.
  induction fs as[|a fs ih];intros ds dt f xs source target hfs hc hs hl hlen hxs;destruct xs as[|x xs];try discriminate;[exact I|].
  destruct hfs as[[haf hab]hfs];destruct hxs as[[ty ->]hxs];cbn[openedDomains DomainsRead];split.
  - apply FreeVariableReplacementReading.replaceFVars_readAt;assumption.
  - intro v;apply ih;[exact hfs|apply update_closed;[exact hc|reflexivity]|apply update_safe;exact hs|
      apply image_law_step;assumption|simpl in hlen;lia|exact hxs].
Qed.
Theorem domains_fit:forall fs ws ds dt source target,DomainsRead ds dt source target fs ws->forall ys,
  HoleMonotonicity.SpineFit cval env phi source(FlatTelescopeAccessibility.readFields ds fs)ys<->
  HoleMonotonicity.SpineFit cval env phi target(FlatTelescopeAccessibility.readFields dt ws)ys.
Proof.
  induction fs as[|a fs ih];intros[|b ws]ds dt source target hr ys;try contradiction;
    destruct ys as[|y ys];cbn[FlatTelescopeAccessibility.readFields HoleMonotonicity.SpineFit];try tauto.
  destruct hr as[he hr];rewrite he,(ih ws(S ds)(S dt)(push y source)(push y target)(hr y)ys);tauto.
Qed.
Theorem domains_nth:forall fs ws ds dt source target,DomainsRead ds dt source target fs ws->
  forall j a b ys,nth_error fs j=Some a->nth_error ws j=Some b->length ys=j->
  interp cval env phi(HoleMonotonicity.consList ys target)(readAt(dt+j)b)=
  interp cval env phi(HoleMonotonicity.consList ys source)(readAt(ds+j)a).
Proof.
  induction fs as[|a fs ih];intros[|b ws]ds dt source target hr j a' b' ys ha hb hy;
    try contradiction;try(destruct j;discriminate).
  destruct hr as[he hr];destruct j as[|j];destruct ys as[|y ys];try discriminate.
  - inversion ha;inversion hb;subst;rewrite !Nat.add_0_r;exact he.
  - cbn[nth_error]in ha,hb;cbn[HoleMonotonicity.consList].
    replace(dt+S j)with(S dt+j)by lia;replace(ds+S j)with(S ds+j)by lia.
    apply(ih ws(S ds)(S dt)(push y source)(push y target)(hr y)j a' b' ys ha hb);simpl in hy;lia.
Qed.
Theorem source_domains_read:forall fs ds dt leaf f xs ws source target,
  ConstructorU4Slots.FieldsScoped ds fs->Scoped(ds+length fs)leaf->ClosedImages f->SafeImages ds dt f->
  FreeVariableReplacementReading.FreeImageLaw cval env phi f ds dt source target->
  length xs=length fs->Openers dt xs->
  targetPiDomsWith xs(replaceFVars f(closeTelescope fs ds leaf))=Some ws->
  DomainsRead ds dt source target fs ws.
Proof.
  intros fs ds dt leaf f xs ws source target hfs hleaf hc hs hl hlen hxs hw.
  assert(hclosed:Forall(fun x=>bvarBound x=0)xs).
  { clear hw hlen hl hs hc hleaf hfs;revert dt hxs;induction xs as[|x xs ih];intros dt hxs;[constructor|].
    destruct hxs as[[ty ->]hxs];constructor;[reflexivity|exact(ih(S dt)hxs)]. }
  rewrite(targetPiDomsWith_restored fs ds leaf f xs hfs hleaf hc hlen hclosed)in hw;inversion hw;subst ws.
  exact(restored_domains_read fs ds dt f xs source target hfs hc hs hl hlen hxs).
Qed.
Theorem source_domains_fit:forall fs ds dt leaf f xs ws source target,
  ConstructorU4Slots.FieldsScoped ds fs->Scoped(ds+length fs)leaf->ClosedImages f->SafeImages ds dt f->
  FreeVariableReplacementReading.FreeImageLaw cval env phi f ds dt source target->
  length xs=length fs->Openers dt xs->
  targetPiDomsWith xs(replaceFVars f(closeTelescope fs ds leaf))=Some ws->forall ys,
  HoleMonotonicity.SpineFit cval env phi source(FlatTelescopeAccessibility.readFields ds fs)ys<->
  HoleMonotonicity.SpineFit cval env phi target(FlatTelescopeAccessibility.readFields dt ws)ys.
Proof. intros;apply domains_fit;eapply source_domains_read;eassumption. Qed.
End Reading.
End RestoredTelescopeReading.
Print Assumptions RestoredTelescopeReading.source_domains_fit.
