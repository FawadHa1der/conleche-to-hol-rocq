(** Exact accepted former telescopes and parameter-agreement runs.
    The parameter and index domain lists are computed from each returned
    declaration independently; agreement is not replaced by syntax equality. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall.
Import ListNotations.
Unset Implicit Arguments.
Module FormerCheckFacts.
Import BlockInstallation.
Definition parameters np cv:=firstn np(fst(InductiveBlocks.piBinders(cv_type cv))).
Definition indices np cv:=skipn np(fst(InductiveBlocks.piBinders(cv_type cv))).
Definition sort cv:=match snd(InductiveBlocks.piBinders(cv_type cv))with ESort s=>s|_=>LZero end.
Lemma mkPis_append:forall xs ys e,InductiveBlocks.mkPis(xs++ys)e=
  InductiveBlocks.mkPis xs(InductiveBlocks.mkPis ys e).
Proof. induction xs;intros;simpl;congruence. Qed.
Lemma piBinders_mkPis_sort:forall ds s,InductiveBlocks.piBinders(InductiveBlocks.mkPis ds(ESort s))=(ds,ESort s).
Proof. induction ds;intros;simpl;[reflexivity|rewrite IHds;reflexivity]. Qed.
Theorem checkBlockTele_telescope:forall ops env np ms cv s,
  checkBlockTele ops env np ms=ret(cv,s)->
  length(parameters np cv)=np /\ length(indices np cv)=InductiveBlocks.ms_nIdx ms /\
  cv_type cv=InductiveBlocks.mkPis(parameters np cv)(InductiveBlocks.mkPis(indices np cv)(ESort s)).
Proof.
  intros ops env np ms cv s hc;destruct(checkBlockTele_shape ops env np ms cv s hc)as[h1[h2[h3[ds hd]]]].
  destruct(InductiveBlocks.stripPis_rebuild _ _ _ _ hd)as[hl ht].
  assert(hp:InductiveBlocks.piBinders(cv_type cv)=(ds,ESort s))by(rewrite <-ht;apply piBinders_mkPis_sort).
  unfold parameters,indices;rewrite hp;cbn[fst];split.
  - rewrite length_firstn,hl;lia.
  - split;[rewrite length_skipn,hl;lia|rewrite <-mkPis_append,firstn_skipn;exact(eq_sym ht)].
Qed.
Theorem checkBlockTele_sort:forall ops env np ms cv s,
  checkBlockTele ops env np ms=ret(cv,s)->sort cv=s.
Proof.
  intros ops env np ms cv s hc;destruct(checkBlockTele_shape ops env np ms cv s hc)as[h1[h2[h3[ds hd]]]].
  destruct(InductiveBlocks.stripPis_rebuild _ _ _ _ hd)as[hl ht];unfold sort;rewrite <-ht,piBinders_mkPis_sort;reflexivity.
Qed.
Definition ParameterAgreement ops env np cv0 cv:=exists ps body qs rest,
  openPisAtFvars np(cv_type cv0)0=Some(ps,body) /\
  openPisAtFvars np(cv_type cv)0=Some(qs,rest) /\
  length qs=length ps /\ checkBlockDomsAt ops env 0 qs(map fvarTypeD ps)np=ret tt.
Theorem checkBlockAgree_runs:forall ops env np cv0 s0 cvs,
  checkBlockAgree ops env np cv0 s0 cvs=ret tt->forall cv s,In(cv,s)cvs->
  ParameterAgreement ops env np cv0 cv /\ forall phi,Level_eval phi s=Level_eval phi s0.
Proof.
  intros ops env np cv0 s0 cvs;induction cvs as[|[cv s]cvs ih];intros hc c u hi;[contradiction|].
  cbn[checkBlockAgree]in hc;apply bind_ok in hc as[[ps body][hp hc]];apply unwrap_ok in hp.
  apply bind_ok in hc as[[qs rest][hq hc]];apply unwrap_ok in hq.
  apply bind_ok in hc as[[][hl hc]];apply guard_ok in hl as[hl _];cbn[fst]in hl;apply Nat.eqb_eq in hl.
  apply bind_ok in hc as[[][hd hc]];cbn[fst]in hd.
  apply bind_ok in hc as[b[he hc]];unfold liftFueled in he;apply unwrap_ok in he.
  apply bind_ok in hc as[[][hb hc]];apply guard_ok in hb as[hb _];subst b.
  destruct hi as[hi|hi];[inversion hi;subst c u|exact(ih hc c u hi)].
  split;[exists ps,body,qs,rest;auto|apply UniverseCompare.isEquiv_sound;exact he].
Qed.
Theorem checkBlockTeles_items:forall ops env np members qs,
  checkBlockTeles ops env np members=ret qs->
  map(fun q=>cv_name(fst q))qs=map(fun ms=>cv_name(InductiveBlocks.ms_cvT ms))members /\
  forall j cv s,nth_error qs j=Some(cv,s)->exists ms,
    nth_error members j=Some ms /\ checkBlockTele ops env np ms=ret(cv,s).
Proof.
  intros ops env np members;induction members as[|ms members ih];intros qs hr;cbn[checkBlockTeles]in hr.
  - inversion hr;subst;split;[reflexivity|intros[|j]cv s hc;discriminate].
  - apply bind_ok in hr as[[cv s][hc hr]];apply bind_ok in hr as[rest[ht hr]];inversion hr;subst qs.
    destruct(ih rest ht)as[hn hi];split.
    + cbn[map fst];rewrite(proj1(checkBlockTele_shape ops env np ms cv s hc)),hn;reflexivity.
    + intros[|j]c u he;cbn[nth_error]in he.
      * inversion he;subst;exists ms;auto.
      * exact(hi j c u he).
Qed.
Theorem checkBlockInds_runs:forall ops env p isRec env' cvs p',
  checkBlockInds ops env p isRec=ret(env',(cvs,p'))->
  exists ms members cv s qs,
    InductiveBlocks.bs_members p=ms::members /\
    checkBlockTele ops env(InductiveBlocks.bs_nP p)ms=ret(cv,s) /\
    checkBlockTeles ops env(InductiveBlocks.bs_nP p)members=ret qs /\
    checkBlockAgree ops env(InductiveBlocks.bs_nP p)cv s qs=ret tt /\
    cvs=cv::map fst qs /\ p'=InductiveBlocks.withSort p s /\
    env'=InductiveBlocks.consBlockInds p' isRec cvs 0 env.
Proof.
  intros ops env p isRec env' cvs p' hc;unfold checkBlockInds in hc.
  destruct(InductiveBlocks.bs_members p)as[|ms members]eqn:hm;[discriminate|].
  apply bind_ok in hc as[[cv s][ht hc]];apply bind_ok in hc as[qs[hqs hc]].
  apply bind_ok in hc as[[][ha hc]];inversion hc;subst;exists ms,members,cv,s,qs;repeat split;assumption||reflexivity.
Qed.
Theorem checkBlockInds_items:forall ops env p isRec env' cvs p',
  checkBlockInds ops env p isRec=ret(env',(cvs,p'))->
  map cv_name cvs=InductiveBlocks.memberNames p /\
  InductiveBlocks.bs_members p'=InductiveBlocks.bs_members p /\
  InductiveBlocks.bs_nP p'=InductiveBlocks.bs_nP p /\
  forall j cv,nth_error cvs j=Some cv->exists ms,
    nth_error(InductiveBlocks.bs_members p)j=Some ms /\
    checkBlockTele ops env(InductiveBlocks.bs_nP p)ms=ret(cv,sort cv) /\
    forall phi,Level_eval phi(sort cv)=Level_eval phi(InductiveBlocks.bs_resSort p').
Proof.
  intros ops env p isRec env' cvs p' hc.
  destruct(checkBlockInds_runs ops env p isRec env' cvs p' hc)as[ms[members[cv[s[qs[hm[ht[hqs[ha[hcs[hp he]]]]]]]]]]].
  subst cvs p';destruct(checkBlockTeles_items ops env(InductiveBlocks.bs_nP p)members qs hqs)as[hn hi].
  split.
  - unfold InductiveBlocks.memberNames;rewrite hm;cbn[map];rewrite map_map,hn,(proj1(checkBlockTele_shape ops env _ ms cv s ht));reflexivity.
  - split;[reflexivity|split;[reflexivity|]].
    intros[|j]c hcv;cbn[nth_error]in hcv.
    + inversion hcv;subst c;exists ms;rewrite hm;split;[reflexivity|].
      rewrite(checkBlockTele_sort ops env _ ms cv s ht);split;[exact ht|intro phi;reflexivity].
    + destruct(nth_error qs j)as[[c' u]|]eqn:hj;rewrite nth_error_map,hj in hcv;[|discriminate].
      inversion hcv;subst c';destruct(hi j c u hj)as[m[hmi hcheck]];exists m;rewrite hm;split;[exact hmi|].
      rewrite(checkBlockTele_sort ops env _ m c u hcheck);split;[exact hcheck|].
      exact(proj2(checkBlockAgree_runs ops env _ cv s qs ha c u(nth_error_In qs j hj))).
Qed.
Lemma name_mem_true:forall n ns,Name_mem n ns=true<->In n ns.
Proof.
  intros n ns;induction ns;cbn[Name_mem];[split;[discriminate|contradiction]|].
  rewrite orb_true_iff,Name_eqb_eq,IHns;split;intros[he|hi];[left;symmetry;exact he|right;exact hi|left;symmetry;exact he|right;exact hi].
Qed.
Lemma name_nodup_true:forall ns,Name_nodup ns=true->NoDup ns.
Proof.
  induction ns;intro hn;[constructor|].
  apply andb_true_iff in hn as[ha ht];apply negb_true_iff in ha;constructor;[intro hi;apply name_mem_true in hi;congruence|apply IHns;exact ht].
Qed.
End FormerCheckFacts.
Print Assumptions FormerCheckFacts.checkBlockInds_runs.
