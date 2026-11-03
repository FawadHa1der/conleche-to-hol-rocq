(** Typed accepted telescopes give each retained field its own typed
    reading and value membership under exactly the preceding fields.
    Normalization equalities come from the executed FlatD derivations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosDeriv FlatPosMono
  FlatReading HoleMono FieldWalkFacts FlatTeleAcc.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorFieldPrefixTyping.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivity
  FlatPositivityMono ConstructorFieldWalk.
Theorem normal_indexed:forall ops env ctx prog n dep e kinds ads nds rest,
  FieldsD ops env ctx prog n dep e kinds ads nds rest->forall j nf,
  nth_error nds j=Some nf->exists a kind,nth_error ads j=Some a /\
    nth_error kinds j=Some kind /\ FlatD ops env ctx prog(dep+j)0 a kind nf.
Proof.
  intros ops env ctx prog n dep e kinds ads nds rest hd;induction hd;intros[|j]nf0 hn;
    simpl in hn;try discriminate.
  - inversion hn;subst nf0;exists a,kind;repeat split;try reflexivity;rewrite Nat.add_0_r;assumption.
  - destruct(IHhd j nf0 hn)as[a0[k[ha[hk hh]]]];exists a0,k;repeat split;try assumption.
    replace(dep+S j)with(S dep+j)by lia;exact hh.
Qed.
Section Typed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem field_typed:forall ops ctx prog,WhnfTypeReading cval env phi ops->
  forall n dep crest kinds ads nds rest,FieldsD ops env ctx prog n dep crest kinds ads nds rest->
  Scoped dep crest->forall rho,TypeAt cval env phi rho dep crest->forall xs,
  HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep nds)xs->
  forall j nf v,nth_error nds j=Some nf->nth_error xs j=Some v->
  TypeAt cval env phi(HoleMonotonicity.consList(firstn j xs)rho)(dep+j)nf /\
  v ∈ˢ interp cval env phi(HoleMonotonicity.consList(firstn j xs)rho)(readAt(dep+j)nf).
Proof.
  intros ops ctx prog hwh n dep crest kinds ads nds rest hd;induction hd;
    intros hs rho ht[|x xs]hf j nf0 v hn hv;
    cbn[FlatTelescopeAccessibility.readFields HoleMonotonicity.SpineFit]in hf;try contradiction.
  - destruct j;discriminate.
  - destruct hf as[hx hxs].
    assert(ha:Scoped dep a)by(destruct hs;unfold Scoped;simpl in *;lia).
    destruct ht as[hw ht];cbn[readAt closeN WellDenoted]in hw;destruct hw as[hwa[hta[hwb htb]]].
    destruct(FlatPositivityReading.flatD_typeReading C M H cval env phi ops ctx prog hwh dep 0 a kind nf H0 ha rho(conj hwa hta))as[hnf he].
    destruct j as[|j].
    + simpl in hn,hv;inversion hn;inversion hv;subst nf0 v;rewrite Nat.add_0_r;split;assumption.
    + simpl in hn,hv;change(TypeAt cval env phi(HoleMonotonicity.consList(firstn j xs)(push x rho))(dep+S j)nf0 /\
        v ∈ˢ interp cval env phi(HoleMonotonicity.consList(firstn j xs)(push x rho))(readAt(dep+S j)nf0)).
      replace(dep+S j)with(S dep+j)by lia;apply(IHhd(scoped_open_body dep a b hs)(push x rho));
        [|exact hxs|exact hn|exact hv].
      change(x ∈ˢ interp cval env phi rho(readAt dep nf))in hx;unfold ST in hx;rewrite <-he in hx.
      unfold TypeAt,readAt;rewrite(closeN_open_binder b dep a 0 ltac:(destruct hs;simpl in *;lia)ltac:(destruct hs;simpl in *;lia));
        split;[apply hwb|apply htb];exact hx.
Qed.
End Typed.
End ConstructorFieldPrefixTyping.
Print Assumptions ConstructorFieldPrefixTyping.field_typed.
