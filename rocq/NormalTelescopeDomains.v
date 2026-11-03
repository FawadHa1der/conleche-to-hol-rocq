(** The checked positivity walk identifies each original field domain with
    its retained normal domain along fitting arguments. Grading supplies
    normalization soundness at precisely those dependent valuations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping FlatPosMono FlatReading FieldWalkFacts FlatTeleAcc HoleMono HoleFrame RecursiveHypothesis.
Import ListNotations.
Unset Implicit Arguments.
Module NormalTelescopeDomains.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono ConstructorFieldWalk.
Lemma fieldsD_opened:forall ops env ctx prog n dep e kinds ads nds rest,
  FieldsD ops env ctx prog n dep e kinds ads nds rest->
  exists vs,openPisAtFvars n e dep=Some(vs,rest) /\ map fvarTypeD vs=ads.
Proof.
  intros ops env ctx prog n dep e kinds ads nds rest hd;induction hd.
  - exists[];split;reflexivity.
  - destruct IHhd as[vs[ho hv]];exists(EFVar dep a::vs);split;[cbn[openPisAtFvars];rewrite ho;reflexivity|cbn[map fvarTypeD];congruence].
Qed.
Section Relation.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Fixpoint TypedReads source target fs gs:Prop:=match fs,gs with
  |[],[]=>True
  |a::fs,b::gs=>interp cval env phi target b=interp cval env phi source a /\
    forall x,x ∈ˢ interp cval env phi source a->TypedReads(push x source)(push x target)fs gs
  |_,_=>False end.
Lemma fit_transfer:forall fs gs source target,TypedReads source target fs gs->forall xs,
  HoleMonotonicity.SpineFit cval env phi source fs xs<->HoleMonotonicity.SpineFit cval env phi target gs xs.
Proof.
  induction fs;intros[|g gs]source target hr[|x xs];try contradiction;cbn[HoleMonotonicity.SpineFit];try tauto.
  destruct hr as[he hr];rewrite he;split;intros[hx hxs];split;[exact hx| |exact hx|].
  - exact(proj1(IHfs gs _ _ (hr x hx)xs)hxs).
  - exact(proj2(IHfs gs _ _ (hr x hx)xs)hxs).
Qed.
End Relation.
Section Derived.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem fieldsD_domains:forall ops ctx prog,WhnfTypeReading cval env phi ops->
  forall n dep e kinds ads nds rest,FieldsD ops env ctx prog n dep e kinds ads nds rest->Scoped dep e->
  forall rho,TypeAt cval env phi rho dep e->
  TypedReads cval env phi rho rho(FlatTelescopeAccessibility.readFields dep nds)(FlatTelescopeAccessibility.readFields dep ads).
Proof.
  intros ops ctx prog hwh n dep e kinds ads nds rest hd;induction hd;intros hs rho ht;[exact I|].
  assert(ha:Scoped dep a)by(destruct hs;unfold Scoped;simpl in *;lia).
  assert(hopen:Scoped(S dep)(instantiate1 b(EFVar dep a)0))by(apply scoped_open_body;exact hs).
  assert(he:readAt(S dep)(instantiate1 b(EFVar dep a)0)=closeN dep 1 b).
  { apply closeN_open_binder;destruct hs;simpl in *;lia. }
  destruct ht as[hw ht];cbn[readAt closeN WellDenoted]in hw;destruct hw as[hwa[hta[hwb htb]]].
  pose proof(proj2(FlatPositivityReading.flatD_typeReading C M H cval env phi ops ctx prog hwh dep 0 a kind nf H0 ha rho(conj hwa hta)))as hn.
  cbn[FlatTelescopeAccessibility.readFields TypedReads];split;[exact hn|].
  intros x hx;change(x ∈ˢ interp cval env phi rho(readAt dep nf))in hx;unfold ST in hx;rewrite <-hn in hx.
  apply IHhd;[exact hopen|unfold TypeAt;rewrite he;split;[apply hwb|apply htb];exact hx].
Qed.
Theorem opened_domains:forall ops ctx prog,WhnfTypeReading cval env phi ops->
  forall n dep e kinds ads nds rest,FieldsD ops env ctx prog n dep e kinds ads nds rest->Scoped dep e->
  forall vs tail,openPisAtFvars n e dep=Some(vs,tail)->forall rho,TypeAt cval env phi rho dep e->
  TypedReads cval env phi rho rho(FlatTelescopeAccessibility.readFields dep nds)(FlatTelescopeAccessibility.readFields dep(map fvarTypeD vs)).
Proof.
  intros ops ctx prog hwh n dep e kinds ads nds rest hd hs vs tail ho rho ht.
  destruct(fieldsD_opened ops env ctx prog n dep e kinds ads nds rest hd)as[vs'[ho' hv]].
  rewrite ho in ho';inversion ho';subst vs' tail;rewrite hv;exact(fieldsD_domains ops ctx prog hwh n dep e kinds ads nds rest hd hs rho ht).
Qed.
Theorem types:forall fs gs source target,TypedReads cval env phi source target fs gs->forall g h,
  (forall xs,HoleMonotonicity.SpineFit cval env phi source fs xs->h xs=g xs)->
  RecursiveHypothesis.piArgs C M H cval env phi target gs h=RecursiveHypothesis.piArgs C M H cval env phi source fs g.
Proof.
  induction fs;intros[|b gs]source target hr g h he;try contradiction;[exact(he[]I)|].
  destruct hr as[hd hr];cbn[RecursiveHypothesis.piArgs];unfold ST in hd;rewrite hd;apply piV_congr;intros x hx.
  apply(IHfs gs(push x source)(push x target)(hr x hx));intros xs hxs;apply(he(x::xs));split;assumption.
Qed.
End Derived.
End NormalTelescopeDomains.
Print Assumptions NormalTelescopeDomains.opened_domains.
Print Assumptions NormalTelescopeDomains.types.
