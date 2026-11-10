(** The actual dependency flag permits replacing precisely the unused
    earlier field slots, preserving both values and well-denotation of
    the selected raw field domain. Parameter prefixes are retained. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockPositivity
  HoleMono CtorReturn BlockParameterValues U4Slots SourceTableDomains SourceTableParameters SourceUnusedDenotation.
Import ListNotations BlockPositivity.
Unset Implicit Arguments.
Module SourceTableUnused.
Module B:=InductiveBlocks.
Module HM:=HoleMonotonicity.
Lemma strip_prefix:forall ds e n,
  B.stripPis(length ds+n)(B.mkPis ds e)=
  option_map(fun q=>(ds++fst q,snd q))(B.stripPis n e).
Proof.
  induction ds;intros e n;cbn[length Nat.add B.mkPis B.stripPis];
    [destruct(B.stripPis n e)as[[fs z]|];reflexivity|].
  rewrite IHds;destruct(B.stripPis n e)as[[fs z]|];reflexivity.
Qed.
Lemma used_prefix:forall np e ds body,B.stripPis np e=Some(ds,body)->forall j,
  structUsedLater e np j=structUsedLater body 0 j.
Proof.
  intros np e ds body hs j;destruct(B.stripPis_rebuild _ _ _ _ hs)as[hl <-].
  unfold structUsedLater;replace(np+j+1)with(length ds+(j+1))by lia;
    rewrite strip_prefix;cbn[Nat.add];destruct(B.stripPis(j+1)body)as[[fs z]|];reflexivity.
Qed.
Theorem raw_missing:forall np nf e ds body fs leaf j i f,
  B.stripPis np e=Some(ds,body)->B.stripPis nf body=Some(fs,leaf)->
  j<i->nth_error fs i=Some f->structUsedLater e np j=false->hasLooseBVar(i-1-j)f=false.
Proof.
  intros np nf e ds body fs leaf j i f hp hf hj hi hu.
  rewrite(used_prefix _ _ _ _ hp j)in hu;destruct(B.stripPis_rebuild _ _ _ _ hf)as[hl <-].
  exact(ConstructorU4Slots.hasLoose_strip_later fs leaf j i f hj hi hu).
Qed.
Lemma missing_predicate:forall e p,hasFvar e=false->
  (forall i,p i->hasLooseBVar i e=false)->HM.NoBVar p e.
Proof.
  induction e as[n|n ty ih|u|c us|a iha b ihb|a iha b ihb|a iha b ihb|a iha v ihv b ihb|lit|t n e ih];
    intros p hf hn;cbn[hasFvar]in hf;cbn[HM.NoBVar];try exact I;try discriminate.
  - intro hp;specialize(hn n hp);cbn[hasLooseBVar]in hn;rewrite Nat.eqb_refl in hn;discriminate.
  - apply orb_false_iff in hf as[ha hb];split.
    + apply iha;[exact ha|intros i hi;exact(proj1(proj1(orb_false_iff _ _)(hn i hi)))].
    + apply ihb;[exact hb|intros i hi;exact(proj2(proj1(orb_false_iff _ _)(hn i hi)))].
  - apply orb_false_iff in hf as[ha hb];split.
    + apply iha;[exact ha|intros i hi;exact(proj1(proj1(orb_false_iff _ _)(hn i hi)))].
    + apply ihb;[exact hb|intros[|i]hi;[contradiction|exact(proj2(proj1(orb_false_iff _ _)(hn i hi)))]].
  - apply orb_false_iff in hf as[ha hb];split.
    + apply iha;[exact ha|intros i hi;exact(proj1(proj1(orb_false_iff _ _)(hn i hi)))].
    + apply ihb;[exact hb|intros[|i]hi;[contradiction|exact(proj2(proj1(orb_false_iff _ _)(hn i hi)))]].
  - apply orb_false_iff in hf as[hav hb];apply orb_false_iff in hav as[ha hv];split;[|split].
    + apply iha;[exact ha|intros i hi;exact(proj1(proj1(orb_false_iff _ _)(proj1(proj1(orb_false_iff _ _)(hn i hi)))))].
    + apply ihv;[exact hv|intros i hi;exact(proj2(proj1(orb_false_iff _ _)(proj1(proj1(orb_false_iff _ _)(hn i hi)))))].
    + apply ihb;[exact hb|intros[|i]hi;[contradiction|exact(proj2(proj1(orb_false_iff _ _)(hn i hi)))]].
  - apply ih;assumption.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem domain:forall np nf e ds body fs leaf i f,
  B.stripPis np e=Some(ds,body)->B.stripPis nf body=Some(fs,leaf)->hasFvar e=false->
  nth_error fs i=Some f->forall xs ys rho,length xs=i->length ys=i->
  (forall j,j<i->structUsedLater e np j=true->nth j xs pt=nth j ys pt)->
  interp cval env phi(HM.consList xs rho)f=interp cval env phi(HM.consList ys rho)f /\
  (WellDenoted cval env phi(HM.consList xs rho)f<->WellDenoted cval env phi(HM.consList ys rho)f).
Proof.
  intros np nf e ds body fs leaf i f hp hf he hfi xs ys rho hx hy agree.
  set(p:=fun k=>k<i /\structUsedLater e np(i-1-k)=false).
  assert(hfree:hasFvar f=false).
  { pose proof(SourceTableDomains.strip_closed _ _ _ _ hf
      (SourceTableParameters.tail_closed _ _ _ _ hp he))as hs.
    rewrite Forall_forall in hs;apply hs;eapply nth_error_In;exact hfi. }
  assert(hmissing:HM.NoBVar p f).
  { apply missing_predicate;[exact hfree|intros k[hk hu]].
    pose proof(raw_missing np nf e ds body fs leaf(i-1-k)i f hp hf ltac:(lia)hfi hu)as hm.
    replace(i-1-(i-1-k))with k in hm by lia;exact hm. }
  assert(hagree:HM.AgreeOff p(HM.consList xs rho)(HM.consList ys rho)).
  { intros k hk;destruct(Nat.lt_ge_cases k i)as[hi|hi].
    - assert(hu:structUsedLater e np(i-1-k)=true).
      { destruct(structUsedLater e np(i-1-k))eqn:hu;[reflexivity|exfalso;apply hk;split;assumption]. }
      pose proof(BlockParameterValues.consList_nth V xs rho pt(i-1-k)ltac:(lia))as hxx.
      pose proof(BlockParameterValues.consList_nth V ys rho pt(i-1-k)ltac:(lia))as hyy.
      replace(length xs-1-(i-1-k))with k in hxx by lia.
      replace(length ys-1-(i-1-k))with k in hyy by lia.
      rewrite hxx,hyy;apply agree;[lia|exact hu].
    - rewrite !ConstructorReturnReading.consList_high by lia;rewrite hx,hy;reflexivity. }
  split;[exact(HM.interp_noBVar cval env phi f p _ _ hmissing hagree)|
    exact(SourceUnusedDenotation.equivalent cval env phi f p _ _ hmissing hagree)].
Qed.
End Reading.
End SourceTableUnused.
Print Assumptions SourceTableUnused.domain.
