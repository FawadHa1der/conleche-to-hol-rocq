(** After formers and before constructors are installed, every planned
    constructor of an accepted block is absent. This uses the complete
    accepted constructor checks, not just partial former acceptance. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity FormerCheckFacts ConstructorGroupFacts AcceptedReadSupport.
Import ListNotations.
Unset Implicit Arguments.
Module TemporaryConstructorAbsence.
Import BlockInstallation BlockPositivity.
Lemma combine_left_present:forall A B(xs:list A)(ys:list B),length xs=length ys->forall x,In x xs->exists y,In(x,y)(combine xs ys).
Proof.
  intros A B xs;induction xs as[|a xs ih];intros[|b ys]hl x hx;try discriminate;try contradiction.
  destruct hx as[<-|hx];[exists b;left;reflexivity|destruct(ih ys ltac:(cbn[length]in hl;lia)x hx)as[y hy];exists y;right;exact hy].
Qed.
Lemma caps_constructors:forall p m isRec,
  caps_ctors(InductiveBlocks.blockCapsAt p m isRec)=
  map(fun ca=>cv_name(fst ca))(InductiveBlocks.ms_ctors(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember)).
Proof.
  intros p m isRec;unfold InductiveBlocks.blockCapsAt;
    destruct(InductiveBlocks.ms_ctors(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember))as[|a[|b cs]];reflexivity.
Qed.
Lemma eta_member:forall p m isRec,caps_eta(InductiveBlocks.blockCapsAt p m isRec)=true->
  In(caps_etaCtor(InductiveBlocks.blockCapsAt p m isRec))(caps_ctors(InductiveBlocks.blockCapsAt p m isRec)).
Proof.
  intros p m isRec;unfold InductiveBlocks.blockCapsAt;
    destruct(InductiveBlocks.ms_ctors(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember))as[|a[|b cs]];cbn[caps_eta caps_etaCtor caps_ctors];intro he;try discriminate;left;reflexivity.
Qed.
Lemma unit_member:forall p m isRec,caps_unitlike(InductiveBlocks.blockCapsAt p m isRec)=true->
  In(caps_etaCtor(InductiveBlocks.blockCapsAt p m isRec))(caps_ctors(InductiveBlocks.blockCapsAt p m isRec)).
Proof.
  intros p m isRec;unfold InductiveBlocks.blockCapsAt;
    destruct(InductiveBlocks.ms_ctors(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember))as[|a[|b cs]];cbn[caps_unitlike caps_etaCtor caps_ctors];intro he;try discriminate;left;reflexivity.
Qed.
Section Accepted.
Variables(ops:CheckerOps)(env0 env1:Env)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctors:list(list(ConstantVal*nat)))(sorts:list(list(list Level))).
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis groups:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sorts).
Lemma members_length:length(InductiveBlocks.bs_members p)=length cvs.
Proof.
  destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ accepted)as[hn[hm rest]].
  apply(f_equal(@length Name))in hn;unfold InductiveBlocks.memberNames in hn;rewrite !length_map in hn;rewrite hm;lia.
Qed.
Theorem fresh:forall cv nf,In(cv,nf)(concat ctors)->Env_find env1(cv_name cv)=None.
Proof. intros cv nf hc;exact(proj1(checkConstantVal_inv _ _ _(AcceptedReadSupport.block_checked _ _ _ _ _ _ _ groups cv nf hc))). Qed.
Theorem member_fresh:forall ms,In ms(InductiveBlocks.bs_members p)->forall cv nf,In(cv,nf)(InductiveBlocks.ms_ctors ms)->Env_find env1(cv_name cv)=None.
Proof.
  intros ms hm cv nf hc;apply fresh with nf;apply in_concat;exists(InductiveBlocks.ms_ctors ms);split;[|exact hc].
  rewrite(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ groups)).
  destruct(combine_left_present _ _ _ _ members_length ms hm)as[cvT hh];apply in_map_iff;exists(ms,cvT);auto.
Qed.
Theorem caps_fresh:forall m name,m<length cvs->In name(caps_ctors(InductiveBlocks.blockCapsAt p m isRec))->Env_find env1 name=None.
Proof.
  intros m name hm hn;rewrite caps_constructors in hn;apply in_map_iff in hn as[[cv nf][he hc]];cbn[fst]in he;subst name.
  eapply member_fresh;[apply nth_In;rewrite members_length;exact hm|exact hc].
Qed.
Theorem eta_absent:forall m,m<length cvs->caps_eta(InductiveBlocks.blockCapsAt p m isRec)=true->
  Env_find env1(caps_etaCtor(InductiveBlocks.blockCapsAt p m isRec))=None.
Proof. intros m hm he;apply(caps_fresh m _ hm);apply eta_member;exact he. Qed.
Theorem unit_absent:forall m,m<length cvs->caps_unitlike(InductiveBlocks.blockCapsAt p m isRec)=true->
  Env_find env1(caps_etaCtor(InductiveBlocks.blockCapsAt p m isRec))=None.
Proof. intros m hm he;apply(caps_fresh m _ hm);apply unit_member;exact he. Qed.
End Accepted.
End TemporaryConstructorAbsence.
Print Assumptions TemporaryConstructorAbsence.caps_fresh.
Print Assumptions TemporaryConstructorAbsence.eta_absent.
