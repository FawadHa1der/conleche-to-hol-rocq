(** Exact simultaneous source substitution, interpreted under its de Bruijn
    replacement vector. Framed replacements may contain source free variables;
    their closed readings are shifted past the surrounding binders. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping ListInstantiation BulkFold CachedBulk.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBulkReading.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping.
Lemma nth_closed:forall vs,Forall(fun v=>bvarBound v=0)vs->forall j,j<length vs->bvarBound(nth j vs(EBVar 0))=0.
Proof. intros vs hs j hj;rewrite Forall_forall in hs;apply hs, nth_In;exact hj. Qed.
Lemma variable:forall vs,Forall(fun v=>bvarBound v=0)vs->forall d k j,
  closeN d k(ListInstantiation.instantiateList(EBVar j)vs k)=
  if j <? k then EBVar j else if j-k <? length vs then
    liftN k 0(readAt d(nth(j-k)vs(EBVar 0)))else EBVar(j-length vs).
Proof.
  intros vs hs d k j;rewrite ListInstantiation.instantiateList_bvar.
  destruct(j <? k);[reflexivity|];destruct(j-k <? length vs)eqn:hj;[|reflexivity].
  apply Nat.ltb_lt in hj;rewrite CachedBulk.instantiate_closed by(rewrite(nth_closed vs hs(j-k)hj);lia).
  unfold readAt;replace k with(0+k)at 1 by lia;apply closeN_shift_cursor;rewrite(nth_closed vs hs(j-k)hj);lia.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Definition insertMany(vals:list V)k(rho:nat->V)i:=
  if i <? k then rho i else if i-k <? length vals then nth(i-k)vals pt else rho(i-length vals).
Definition values vs d k rho:=map(fun v=>interp cval env phi(shiftE k 0 rho)(readAt d v))vs.
Definition target vs d k rho:=insertMany(values vs d k rho)k rho.
Lemma values_push:forall vs d k rho x,values vs d(S k)(push x rho)=values vs d k rho.
Proof. intros;unfold values;apply map_ext;intro e;apply interp_ext;apply shiftE_succ_push. Qed.
Lemma target_push:forall vs d k rho x i,target vs d(S k)(push x rho)i=push x(target vs d k rho)i.
Proof.
  intros vs d k rho x[|i];unfold target;rewrite values_push;unfold insertMany,push;[reflexivity|].
  change((if i <? k then rho i else if i-k <? length(values vs d k rho)then nth(i-k)(values vs d k rho)pt
    else match S i-length(values vs d k rho)with 0=>x|S j=>rho j end)=
    (if i <? k then rho i else if i-k <? length(values vs d k rho)then nth(i-k)(values vs d k rho)pt else rho(i-length(values vs d k rho)))).
  destruct(i <? k)eqn:hk;[reflexivity|];destruct(i-k <? length(values vs d k rho))eqn:hv;[reflexivity|].
  apply Nat.ltb_ge in hk,hv;replace(S i-length(values vs d k rho))with(S(i-length(values vs d k rho)))by lia;reflexivity.
Qed.
Lemma value_nth:forall vs d k rho j,j<length vs->
  nth j(values vs d k rho)pt=interp cval env phi(shiftE k 0 rho)(readAt d(nth j vs(EBVar 0))).
Proof.
  intros vs d k rho j hj;unfold values;rewrite nth_indep with(d':=interp cval env phi(shiftE k 0 rho)(readAt d(EBVar 0)))by(rewrite length_map;exact hj).
  exact(map_nth (fun v=>interp cval env phi(shiftE k 0 rho)(readAt d v)) vs (EBVar 0) j).
Qed.
Theorem reading:forall e vs d k rho,hasFvar e=false->Forall(fun v=>bvarBound v=0)vs->
  interp cval env phi rho(closeN d k(ListInstantiation.instantiateList e vs k))=
  interp cval env phi(target vs d k rho)e.
Proof.
  induction e;intros vs d k rho hf hv;cbn[hasFvar]in hf;try discriminate.
  - rewrite variable by exact hv;change(interp cval env phi rho(if n <? k then EBVar n else if n-k <? length vs then liftN k 0(readAt d(nth(n-k)vs(EBVar 0)))else EBVar(n-length vs))=target vs d k rho n).
    unfold target,insertMany;assert(hlen:length(values vs d k rho)=length vs)by(apply length_map);rewrite hlen.
    destruct(n <? k);[reflexivity|];destruct(n-k <? length vs)eqn:hn;[|reflexivity].
    rewrite interp_liftN,value_nth by(apply Nat.ltb_lt;exact hn);reflexivity.
  - rewrite BulkFold.sort_node;reflexivity.
  - rewrite BulkFold.const_node;reflexivity.
  - apply orb_false_iff in hf as[hf ha];rewrite ListInstantiation.instantiateList_app;cbn[closeN interp];rewrite(IHe1 _ _ _ _ hf hv),(IHe2 _ _ _ _ ha hv);reflexivity.
  - apply orb_false_iff in hf as[hA hb];rewrite ListInstantiation.instantiateList_lam;cbn[closeN interp];rewrite(IHe1 _ _ _ _ hA hv).
    apply lamV_congr;intros x hx;rewrite(IHe2 _ _ _ _ hb hv);apply interp_ext;apply target_push.
  - apply orb_false_iff in hf as[hA hb];rewrite BulkFold.forall_node;cbn[closeN interp];rewrite(IHe1 _ _ _ _ hA hv).
    apply piV_congr;intros x hx;rewrite(IHe2 _ _ _ _ hb hv);apply interp_ext;apply target_push.
  - apply orb_false_iff in hf as[hab hc];apply orb_false_iff in hab as[hA hb];rewrite BulkFold.let_node;cbn[closeN interp].
    rewrite(IHe2 _ _ _ _ hb hv),(IHe3 _ _ _ _ hc hv);apply interp_ext;apply target_push.
  - rewrite BulkFold.literal_node;destruct l;reflexivity.
  - rewrite BulkFold.proj_node;cbn[closeN interp];rewrite(IHe _ _ _ _ hf hv);reflexivity.
Qed.
Lemma reading_under:forall e vs d k rho x,hasFvar e=false->Forall(fun v=>bvarBound v=0)vs->
  interp cval env phi(push x rho)(closeN d(S k)(ListInstantiation.instantiateList e vs(S k)))=
  interp cval env phi(push x(target vs d k rho))e.
Proof. intros;rewrite reading by assumption;apply interp_ext;apply target_push. Qed.
Definition DenotedValues vs d k rho:=Forall(fun v=>WellDenoted cval env phi(shiftE k 0 rho)(readAt d v))vs.
Lemma denoted_values_push:forall vs d k rho x,DenotedValues vs d k rho->DenotedValues vs d(S k)(push x rho).
Proof.
  intros vs d k rho x hs;unfold DenotedValues in *;rewrite Forall_forall in *;intros e he.
  apply(proj2(WellDenoted_ext cval env phi(readAt d e)(shiftE_succ_push k x rho)));apply hs;exact he.
Qed.
Lemma target_denoted_push:forall e vs d k rho x,
  WellDenoted cval env phi(target vs d(S k)(push x rho))e <->
  WellDenoted cval env phi(push x(target vs d k rho))e.
Proof. intros;apply WellDenoted_ext;apply target_push. Qed.
Theorem denotation:forall e vs d k rho,hasFvar e=false->Forall(fun v=>bvarBound v=0)vs->DenotedValues vs d k rho->
  (WellDenoted cval env phi rho(closeN d k(ListInstantiation.instantiateList e vs k)) <->
   WellDenoted cval env phi(target vs d k rho)e).
Proof.
  induction e;intros vs d k rho hf hv hw;cbn[hasFvar]in hf;try discriminate.
  - rewrite variable by exact hv;destruct(n <? k);[reflexivity|];destruct(n-k <? length vs)eqn:hn;[|reflexivity].
    cbn[WellDenoted];split;[intro;exact I|intro].
    apply(proj2(WellDenoted_liftN cval env phi(readAt d(nth(n-k)vs(EBVar 0)))k 0 rho)).
    unfold DenotedValues in hw;rewrite Forall_forall in hw;apply hw,nth_In;apply Nat.ltb_lt;exact hn.
  - rewrite BulkFold.sort_node;reflexivity.
  - rewrite BulkFold.const_node;reflexivity.
  - apply orb_false_iff in hf as[hf ha];rewrite ListInstantiation.instantiateList_app;cbn[closeN WellDenoted].
    rewrite(IHe1 _ _ _ _ hf hv hw),(IHe2 _ _ _ _ ha hv hw),!reading by assumption;reflexivity.
  - apply orb_false_iff in hf as[hA hb];rewrite ListInstantiation.instantiateList_lam;cbn[closeN WellDenoted].
    rewrite(IHe1 _ _ _ _ hA hv hw),reading by assumption.
    assert(hbody:forall x,WellDenoted cval env phi(push x rho)(closeN d(S k)(ListInstantiation.instantiateList e2 vs(S k))) <->
      WellDenoted cval env phi(push x(target vs d k rho))e2).
    { intro x;rewrite(IHe2 _ _ _ _ hb hv(denoted_values_push _ _ _ _ _ hw));apply target_denoted_push. }
    setoid_rewrite hbody;setoid_rewrite(reading_under e2 vs d k rho _ hb hv);reflexivity.
  - apply orb_false_iff in hf as[hA hb];rewrite BulkFold.forall_node;cbn[closeN WellDenoted].
    rewrite(IHe1 _ _ _ _ hA hv hw),reading by assumption.
    assert(hbody:forall x,WellDenoted cval env phi(push x rho)(closeN d(S k)(ListInstantiation.instantiateList e2 vs(S k))) <->
      WellDenoted cval env phi(push x(target vs d k rho))e2).
    { intro x;rewrite(IHe2 _ _ _ _ hb hv(denoted_values_push _ _ _ _ _ hw));apply target_denoted_push. }
    setoid_rewrite hbody;setoid_rewrite(reading_under e2 vs d k rho _ hb hv);reflexivity.
  - apply orb_false_iff in hf as[hab hc];apply orb_false_iff in hab as[hA hb];rewrite BulkFold.let_node;cbn[closeN WellDenoted].
    rewrite(IHe2 _ _ _ _ hb hv hw),reading by assumption.
    rewrite(IHe3 _ _ _ _ hc hv(denoted_values_push _ _ _ _ _ hw)),target_denoted_push;reflexivity.
  - rewrite BulkFold.literal_node;destruct l;reflexivity.
  - rewrite BulkFold.proj_node;cbn[closeN WellDenoted];rewrite(IHe _ _ _ _ hf hv hw);reflexivity.
Qed.
Fixpoint prefix(vals:list V)(rho:nat->V):nat->V:=match vals with []=>rho|v::vs=>push v(prefix vs rho)end.
Lemma prefix_lookup:forall vals rho i,prefix vals rho i=if i <? length vals then nth i vals pt else rho(i-length vals).
Proof.
  induction vals;intros rho[|i];cbn[prefix length nth push];try reflexivity.
  exact(IHvals rho i).
Qed.
Lemma target_zero:forall vs d rho i,target vs d 0 rho i=
  prefix(map(fun v=>interp cval env phi rho(readAt d v))vs)rho i.
Proof.
  intros;unfold target,insertMany;cbn[Nat.ltb];rewrite Nat.sub_0_r,prefix_lookup.
  assert(he:values vs d 0 rho=map(fun v=>interp cval env phi rho(readAt d v))vs).
  { unfold values;apply map_ext;intro e;apply interp_ext;apply shiftE_zero. }
  rewrite he;reflexivity.
Qed.
Theorem reading_zero:forall e vs d rho,hasFvar e=false->Forall(fun v=>bvarBound v=0)vs->
  interp cval env phi rho(readAt d(ListInstantiation.instantiateList e vs 0))=
  interp cval env phi(prefix(map(fun v=>interp cval env phi rho(readAt d v))vs)rho)e.
Proof. intros;unfold readAt at 1;rewrite reading by assumption;apply interp_ext;apply target_zero. Qed.
Theorem denotation_zero:forall e vs d rho,hasFvar e=false->Forall(fun v=>bvarBound v=0)vs->
  Forall(fun v=>WellDenoted cval env phi rho(readAt d v))vs->
  (WellDenoted cval env phi rho(readAt d(ListInstantiation.instantiateList e vs 0)) <->
   WellDenoted cval env phi(prefix(map(fun v=>interp cval env phi rho(readAt d v))vs)rho)e).
Proof.
  intros e vs d rho hf hv hw;unfold readAt at 1;rewrite denotation by(try assumption;
    unfold DenotedValues;rewrite Forall_forall in *;intros v he;
    apply(proj2(WellDenoted_ext cval env phi(readAt d v)(shiftE_zero rho)));apply hw;exact he).
  apply WellDenoted_ext;apply target_zero.
Qed.
End Reading.
End SourceBulkReading.
Print Assumptions SourceBulkReading.reading.

Print Assumptions SourceBulkReading.denotation.
