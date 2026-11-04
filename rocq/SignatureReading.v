(** Retagging declaration metadata while preserving signatures, definition
    bodies and projection tables preserves the set interpretation and its
    model. This is semantic transport only: checker callbacks and recursor
    reduction behavior are not asserted to be operationally invariant. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics.
Import ListNotations.
Unset Implicit Arguments.
Module SignatureReading.
Definition Same(a b:ConstantInfo):=toConstantVal a=toConstantVal b /\ const_value a=const_value b.
Definition Related(env env':Env):=Forall2 Same(env_consts env)(env_consts env') /\ env_tables env=env_tables env'.
Lemma name_same:forall a b,Same a b->ci_name a=ci_name b.
Proof. intros a b[hc hv];change(cv_name(toConstantVal a)=cv_name(toConstantVal b));rewrite hc;reflexivity. Qed.
Lemma reflexive:forall env,Related env env.
Proof. intros[cs ts];split;[induction cs;constructor;auto;split;reflexivity|reflexivity]. Qed.
Lemma symmetric:forall env env',Related env env'->Related env' env.
Proof. intros env env'[hc ht];split;[induction hc;constructor;auto;destruct H;split;congruence|symmetry;exact ht]. Qed.
Lemma cons:forall env env' a b,Related env env'->Same a b->
  Related(mkEnv(a::env_consts env)(env_tables env))(mkEnv(b::env_consts env')(env_tables env')).
Proof. intros env env' a b[hc ht]hab;split;[constructor;assumption|exact ht]. Qed.
Lemma find_related:forall xs ys,Forall2 Same xs ys->forall c a,find_const xs c=Some a->
  exists b,find_const ys c=Some b /\ Same a b.
Proof.
  intros xs ys h;induction h;intros c a ha;[discriminate|].
  cbn[find_const]in ha|-*;rewrite <-(name_same _ _ H);destruct(Name_eqb(ci_name x)c)eqn:hn.
  - inversion ha;subst a;exists y;auto.
  - exact(IHh c a ha).
Qed.
Lemma lookup:forall env env',Related env env'->forall c a,Env_find env c=Some a->
  exists b,Env_find env' c=Some b /\ Same a b.
Proof. intros env env'[hc ht];apply(find_related _ _ hc). Qed.
Lemma signatures:forall env env',Related env env'->forall c,
  option_map toConstantVal(Env_find env c)=option_map toConstantVal(Env_find env' c).
Proof.
  intros env env' h c;destruct(Env_find env c)as[a|]eqn:ha.
  - destruct(lookup _ _ h c a ha)as[b[hb[he _]]];rewrite hb;cbn;rewrite he;reflexivity.
  - destruct(Env_find env' c)as[b|]eqn:hb;[|reflexivity].
    destruct(lookup _ _ (symmetric _ _ h)c b hb)as[a[ha' _]];congruence.
Qed.
Lemma member:forall xs ys,Forall2 Same xs ys->forall a,In a xs->exists b,In b ys /\ Same a b.
Proof.
  intros xs ys h;induction h;intros a ha;[contradiction|].
  destruct ha as[<-|ha];[exists y;split;[left;reflexivity|exact H]|].
  destruct(IHh a ha)as[b[hb hab]];exists b;split;[right;exact hb|exact hab].
Qed.
Lemma literal_params:forall env env',Related env env'->forall c,literalLevelParams env c=literalLevelParams env' c.
Proof.
  intros env env' h c;pose proof(signatures _ _ h c)as hs;unfold literalLevelParams.
  destruct(Env_find env c), (Env_find env' c);cbn[option_map]in hs;try discriminate;[injection hs as hs;rewrite hs;reflexivity|reflexivity].
Qed.
Lemma nat_wf:forall env env',Related env env'->natLit_wf env->natLit_wf env'.
Proof.
  intros env env' h[a[b[ha[hla[hb hlb]]]]];destruct(lookup _ _ h _ _ ha)as[a'[ha'[he _]]];
    destruct(lookup _ _ h _ _ hb)as[b'[hb'[he' _]]];exists a',b';rewrite <-he,<-he';auto.
Qed.
Lemma str_wf:forall env env',Related env env'->strLit_wf env->strLit_wf env'.
Proof.
  intros env env' h[hn[a[b[c[d[e[ha[hla[hb[hlb[hc[hlc[hd[hld[he hle]]]]]]]]]]]]]]];
    split;[exact(nat_wf _ _ h hn)|].
  destruct(lookup _ _ h _ _ ha)as[a'[ha'[hea _]]];destruct(lookup _ _ h _ _ hb)as[b'[hb'[heb _]]];
    destruct(lookup _ _ h _ _ hc)as[c'[hc'[hec _]]];destruct(lookup _ _ h _ _ hd)as[d'[hd'[hed _]]];
    destruct(lookup _ _ h _ _ he)as[e'[he'[hee _]]];exists a',b',c',d',e';rewrite <-hea,<-heb,<-hec,<-hed,<-hee;repeat split;assumption.
Qed.
Lemma projection:forall env env',Related env env'->forall n i,Env_findProj env n i=Env_findProj env' n i.
Proof.
  intros env env' h n i;unfold Env_findProj,Env_findTable;rewrite(proj2 h).
  pose proof(signatures _ _ h n)as hs;destruct(Env_find env n),(Env_find env' n);try reflexivity;discriminate.
Qed.
Section Semantics.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env env':Env).
Hypothesis related:Related env env'.
Lemma char_list:forall phi cs,interp_charList cval env phi cs=interp_charList cval env' phi cs.
Proof. intros phi cs;induction cs;cbn[interp_charList];rewrite(literal_params _ _ related);[reflexivity|rewrite IHcs;reflexivity]. Qed.
Theorem reading:forall e phi rho,interp cval env phi rho e=interp cval env' phi rho e.
Proof.
  induction e;intros phi rho;cbn[interp];try reflexivity.
  - pose proof(signatures _ _ related n)as hs;destruct(Env_find env n), (Env_find env' n);cbn[option_map]in hs;
      try discriminate;[injection hs as hs;rewrite hs;reflexivity|reflexivity].
  - rewrite IHe1,IHe2;reflexivity.
  - rewrite IHe1;apply lamV_congr;intros x hx;apply IHe2.
  - rewrite IHe1;apply piV_congr;intros x hx;apply IHe2.
  - rewrite IHe2;apply IHe3.
  - destruct l;[reflexivity|unfold interp_strLit;rewrite char_list;reflexivity].
  - rewrite IHe;reflexivity.
Qed.
Theorem well_denoted:forall e phi rho,WellDenoted cval env phi rho e->WellDenoted cval env' phi rho e.
Proof.
  induction e;intros phi rho hw;cbn[WellDenoted]in hw|-*;try exact hw.
  - destruct hw as[ci[hci hl]];destruct(lookup _ _ related _ _ hci)as[ci'[hci'[he _]]];exists ci';rewrite <-he;auto.
  - destruct hw as[hf[ha[mode[A[B[hfmem[hamem[hprop htype]]]]]]]];split;[apply IHe1;exact hf|split;[apply IHe2;exact ha|]].
    exists mode,A,B;rewrite <-(reading e1 phi rho),<-(reading e2 phi rho);auto.
  - destruct hw as[hd[ht[hb[B[hm hB]]]]];rewrite <-(reading e1 phi rho);split;[apply IHe1;exact hd|split;[exact ht|split]].
    + intros x hx;apply IHe2;apply hb;exact hx.
    + exists B;split;[intros x hx;rewrite <-(reading e2 phi(push x rho));apply hm;exact hx|exact hB].
  - destruct hw as[hd[ht[hb hB]]];rewrite <-(reading e1 phi rho);split;[apply IHe1;exact hd|split;[exact ht|split]].
    + intros x hx;apply IHe2;apply hb;exact hx.
    + intros x hx;rewrite <-(reading e2 phi(push x rho));apply hB;exact hx.
  - destruct hw as[hv hb];split;[apply IHe2;exact hv|rewrite <-(reading e2 phi rho);apply IHe3;exact hb].
  - destruct l;[apply(nat_wf _ _ related)|apply(str_wf _ _ related)];exact hw.
  - destruct hw as[hp he];split;[rewrite <-(projection _ _ related);exact hp|apply IHe;exact he].
Qed.
End Semantics.
Section Models.
Context{V:Type}{ST:SetTheory V}.
Definition model:forall env env',Related env env'->EnvModel env->EnvModel env'.
Proof.
  intros env env' hr m;refine(mkEnvModel env'(em_cval m)(em_cval_congr m) _ _ _ _ _ _).
  - intros c ci hc phi rho ls hl;destruct(lookup _ _(symmetric _ _ hr)_ _ hc)as[old[ho[he hv]]].
    rewrite he in hl|-*;destruct(@em_type_ok V ST env m c old ho phi rho ls hl)as[hw[ht hm]].
    split;[exact(well_denoted _ _ _ hr _ _ _ hw)|].
    rewrite <-(reading _ _ _ hr _ _ _),<-(reading _ _ _ hr _ _ _);auto.
  - intros ci hci phi rho;destruct(member _ _(proj1(symmetric _ _ hr))_ hci)as[old[ho hs]].
    destruct hs as[he hv];pose proof(name_same _ _(conj he hv))as hn;rewrite he,hn.
    destruct(@em_mem V ST env m old ho phi rho)as[hw hm];split;[exact(well_denoted _ _ _ hr _ _ _ hw)|rewrite <-(reading _ _ _ hr _ _ _);exact hm].
  - intros c ci v hc hv phi rho ls hl;destruct(lookup _ _(symmetric _ _ hr)_ _ hc)as[old[ho[he hvalue]]].
    rewrite he in hl|-*;rewrite hvalue in hv;destruct(@em_unfold V ST env m c old v ho hv phi rho ls hl)as[hw hm];split;
      [exact(well_denoted _ _ _ hr _ _ _ hw)|rewrite <-(reading _ _ _ hr _ _ _);exact hm].
  - intros ci psi hc;destruct(lookup _ _(symmetric _ _ hr)_ _ hc)as[old[ho _]];exact(@em_false_empty V ST env m old psi ho).
  - intros ci psi hc;destruct(lookup _ _(symmetric _ _ hr)_ _ hc)as[old[ho _]];exact(@em_empty_empty V ST env m old psi ho).
  - intros ci u phi A a b hc hA ha hb;destruct(lookup _ _(symmetric _ _ hr)_ _ hc)as[old[ho[he _]]];rewrite he.
    exact(@em_eq_law V ST env m old u phi A a b ho hA ha hb).
Defined.
End Models.
End SignatureReading.
Print Assumptions SignatureReading.model.
