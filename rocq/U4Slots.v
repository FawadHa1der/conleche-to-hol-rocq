(** U4 on the installer's retained normal telescope. A rejected dependency
    bit becomes actual absence of the recursive slot from every later
    closed field reading, not merely a metadata assertion. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping
  HoleMono FlatPosMono FlatPosAcc BoundInvariant FieldWalkFacts FlatTeleAcc.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorU4Slots.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping.
Module B := InductiveBlocks.
Module HM := HoleMonotonicity.
Module BI := PositivityBoundInvariant.
Module FA := FlatPositivityAcc.
Module FT := FlatTelescopeAccessibility.
Fixpoint FieldsScoped dep fs : Prop := match fs with []=>True | f::fs=>FlatPositivityMono.Scoped dep f /\ FieldsScoped(S dep)fs end.
Lemma abstract1_range : forall e dep k,fvarRange e<=S dep -> fvarRange(abstract1 e dep k)<=dep.
Proof.
  induction e;intros dep k hf;simpl in *;try lia.
  - destruct(n =? dep)eqn:he;simpl;[lia|apply Nat.eqb_neq in he;lia].
  - specialize(IHe1 dep k);specialize(IHe2 dep k);lia.
  - specialize(IHe1 dep k);specialize(IHe2 dep(S k));lia.
  - specialize(IHe1 dep k);specialize(IHe2 dep(S k));lia.
  - specialize(IHe1 dep k);specialize(IHe2 dep k);specialize(IHe3 dep(S k));lia.
  - apply IHe;exact hf.
Qed.
Lemma closeTelescope_fvarRange : forall fs dep rest,FieldsScoped dep fs -> fvarRange rest<=dep+length fs ->
  fvarRange(closeTelescope fs dep rest)<=dep.
Proof.
  induction fs as[|f fs ih];intros dep rest hf hr;simpl in *;[lia|].
  destruct hf as[[hff hfb]hf];apply Nat.max_lub;[exact hff|].
  apply abstract1_range;apply ih;[exact hf|lia].
Qed.
Theorem closeN_telescope : forall fs dep rest,FieldsScoped dep fs -> fvarRange rest<=dep+length fs ->
  readAt dep(closeTelescope fs dep rest)=B.mkPis(FT.readFields dep fs)(readAt(dep+length fs)rest).
Proof.
  induction fs as[|f fs ih];intros dep rest hf hr;[simpl;rewrite Nat.add_0_r;reflexivity|].
  destruct hf as[hf hfs];cbn [closeTelescope readAt closeN FT.readFields B.mkPis].
  rewrite(closeN_abstract1(closeTelescope fs(S dep)rest)dep 0).
  - change(EForall(readAt dep f)(readAt(S dep)(closeTelescope fs(S dep)rest))=
      EForall(readAt dep f)(B.mkPis(FT.readFields(S dep)fs)(readAt(dep+S(length fs))rest))).
    rewrite(ih(S dep)rest hfs ltac:(simpl in hr;lia));replace(S dep+length fs)with(dep+S(length fs))by lia;reflexivity.
  - apply closeTelescope_fvarRange;[exact hfs|simpl in hr;lia].
Qed.
Lemma hasLoose_closeN_low : forall e d k i,i<k -> hasLooseBVar i(closeN d k e)=hasLooseBVar i e.
Proof.
  induction e;intros d k i hi;simpl;try reflexivity.
  - assert(he : (i =? k+(d-1-n))=false)by(apply Nat.eqb_neq;lia);exact he.
  - rewrite IHe1,IHe2 by exact hi;reflexivity.
  - rewrite IHe1 by exact hi;rewrite IHe2 by lia;reflexivity.
  - rewrite IHe1 by exact hi;rewrite IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2 by exact hi;rewrite IHe3 by lia;reflexivity.
  - apply IHe;exact hi.
Qed.
Lemma stripPis_closeN_inv : forall n e d k bs rest,
  B.stripPis n(closeN d k e)=Some(bs,rest) ->
  exists ads tail,B.stripPis n e=Some(ads,tail) /\ rest=closeN d(k+n)tail.
Proof.
  induction n;intros e d k bs rest hs;simpl in hs.
  - inversion hs;subst;exists [],e;split;[reflexivity|rewrite Nat.add_0_r;reflexivity].
  - destruct e;cbn [closeN B.stripPis] in hs;try discriminate.
    destruct(B.stripPis n(closeN d(S k)e2))as[[ds tail]|]eqn:ht;simpl in hs;try discriminate;inversion hs;subst bs rest.
    destruct(IHn e2 d(S k)ds tail ht)as[ads[z[hz he]]].
    exists(e1::ads),z;split;[simpl;rewrite hz;reflexivity|rewrite he;f_equal;lia].
Qed.
Lemma stripPis_mkPis : forall n fs rest,n<=length fs ->
  B.stripPis n(B.mkPis fs rest)=Some(firstn n fs,B.mkPis(skipn n fs)rest).
Proof.
  induction n;intros[|f fs]rest hn;simpl in *;try lia;try reflexivity.
  rewrite IHn by lia;reflexivity.
Qed.
Lemma hasLoose_mkPis_field : forall fs rest i j f,nth_error fs j=Some f ->
  hasLooseBVar i(B.mkPis fs rest)=false -> hasLooseBVar(i+j)f=false.
Proof.
  induction fs as[|a fs ih];intros rest i[|j]f hf hn;simpl in hf;try discriminate.
  - inversion hf;subst f;simpl in hn;apply orb_false_iff in hn;rewrite Nat.add_0_r;tauto.
  - simpl in hn;apply orb_false_iff in hn as[ha hb];replace(i+S j)with(S i+j)by lia;eapply ih;eauto.
Qed.
Lemma hasLoose_strip_later : forall fs rest j l f,j<l -> nth_error fs l=Some f ->
  structUsedLater(B.mkPis fs rest)0 j=false -> hasLooseBVar(l-1-j)f=false.
Proof.
  intros fs rest j l f hj hf hu;assert(hl : l<length fs)by(apply nth_error_Some;rewrite hf;discriminate).
  unfold structUsedLater in hu;simpl in hu;rewrite stripPis_mkPis in hu by lia.
  assert(hnth : nth_error(skipn(S j)fs)(l-S j)=Some f).
  { rewrite nth_error_skipn;replace(S j+(l-S j))with l by lia;exact hf. }
  replace(j+1)with(S j)in hu by lia.
  pose proof(hasLoose_mkPis_field(skipn(S j)fs)rest 0(l-S j)f hnth hu)as hh.
  replace(0+(l-S j))with(l-1-j)in hh by lia;exact hh.
Qed.
Lemma structUsedLater_closeN : forall e dep j bs rest,
  B.stripPis(S j)(readAt dep e)=Some(bs,rest) -> structUsedLater e 0 j=false ->
  structUsedLater(readAt dep e)0 j=false.
Proof.
  intros e dep j bs rest hs hu;unfold readAt in hs.
  destruct(stripPis_closeN_inv(S j)e dep 0 bs rest hs)as[ads[tail[ht he]]].
  unfold structUsedLater,readAt in *;simpl in hu|-*;replace(j+1)with(S j)in *by lia;rewrite ht in hu;rewrite hs.
  rewrite he,hasLoose_closeN_low by lia;exact hu.
Qed.
Theorem u4_normal_field_unused : forall nds dep rest j l nd,
  FieldsScoped dep nds -> fvarRange rest<=dep+length nds -> j<l -> nth_error nds l=Some nd ->
  structUsedLater(closeTelescope nds dep rest)0 j=false ->
  hasLooseBVar(l-1-j)(readAt(dep+l)nd)=false.
Proof.
  intros nds dep rest j l nd hscope hrest hj hnd hu.
  assert(hnth : nth_error(FT.readFields dep nds)l=Some(readAt(dep+l)nd)).
  { clear hscope hrest hu hj;revert dep l nd hnd;induction nds;intros dep[|l]nd hnd;simpl in *;try discriminate.
    - inversion hnd;subst;rewrite Nat.add_0_r;reflexivity.
    - rewrite IHnds with(nd:=nd)by exact hnd;f_equal;f_equal;lia. }
  assert(hl : l<length(FT.readFields dep nds))by(apply nth_error_Some;rewrite hnth;discriminate).
  assert(hused : structUsedLater(readAt dep(closeTelescope nds dep rest))0 j=false).
  { eapply structUsedLater_closeN;[rewrite(closeN_telescope nds dep rest hscope hrest);apply stripPis_mkPis;lia|exact hu]. }
  rewrite(closeN_telescope nds dep rest hscope hrest)in hused;eapply hasLoose_strip_later;eauto.
Qed.
Lemma closeN_noFVars : forall e d k,HM.NoBVar(fun _=>False)(closeN d k e).
Proof.
  induction e;intros d k;simpl;try tauto.
  - split;[apply IHe1|apply IHe2].
  - split;[apply IHe1|eapply BI.noBVar_mono;[|apply IHe2]];intros[|i]hi;contradiction.
  - split;[apply IHe1|eapply BI.noBVar_mono;[|apply IHe2]];intros[|i]hi;contradiction.
  - split;[apply IHe1|split;[apply IHe2|eapply BI.noBVar_mono;[|apply IHe3]]];intros[|i]hi;contradiction.
  - apply IHe.
Qed.
Lemma noBVar_of_hasLoose : forall e j,HM.NoBVar(fun _=>False)e -> hasLooseBVar j e=false -> HM.NoBVar(fun i=>i=j)e.
Proof.
  induction e;intros j hf hn;simpl in *;try tauto.
  - apply Nat.eqb_neq in hn;congruence.
  - apply orb_false_iff in hn;split;[apply IHe1|apply IHe2];tauto.
  - apply orb_false_iff in hn as[ha hb];split;[apply IHe1;tauto|].
    eapply BI.noBVar_mono;[|apply IHe2 with(j:=S j);[eapply BI.noBVar_mono;[|exact(proj2 hf)];tauto|exact hb]].
    intros[|i]hi;[contradiction|simpl in hi;lia].
  - apply orb_false_iff in hn as[ha hb];split;[apply IHe1;tauto|].
    eapply BI.noBVar_mono;[|apply IHe2 with(j:=S j);[eapply BI.noBVar_mono;[|exact(proj2 hf)];tauto|exact hb]].
    intros[|i]hi;[contradiction|simpl in hi;lia].
  - apply orb_false_iff in hn as[hab hc];apply orb_false_iff in hab as[ha hb];split;[apply IHe1;tauto|split;[apply IHe2;tauto|]].
    eapply BI.noBVar_mono;[|apply IHe3 with(j:=S j);[eapply BI.noBVar_mono;[|exact(proj2(proj2 hf))];tauto|exact hc]].
    intros[|i]hi;[contradiction|simpl in hi;lia].
  - apply IHe;assumption.
Qed.
Theorem u4_normal_field_noBVar : forall nds dep rest j l nd,
  FieldsScoped dep nds -> fvarRange rest<=dep+length nds -> j<l -> nth_error nds l=Some nd ->
  structUsedLater(closeTelescope nds dep rest)0 j=false ->
  HM.NoBVar(fun i=>i=l-1-j)(readAt(dep+l)nd).
Proof.
  intros;apply noBVar_of_hasLoose;[apply closeN_noFVars|eapply u4_normal_field_unused;eauto].
Qed.
End ConstructorU4Slots.
Print Assumptions ConstructorU4Slots.u4_normal_field_noBVar.
