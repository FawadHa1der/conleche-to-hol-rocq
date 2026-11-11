(** Exact upstream occDeep: member names in free-variable annotations
    count, while projection tags and literals do not. This is the common
    syntactic predicate for name-free normalization and nested crest laws. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity FormerCheckFacts.
Import ListNotations.
Unset Implicit Arguments.
Module MemberNameSyntax.
Import BlockInstallation BlockPositivity.
Fixpoint occDeep names e:=match e with
  |EFVar _ ty=>occDeep names ty
  |EConst n _=>Name_mem n names
  |EApp f a|ELam f a|EForall f a=>occDeep names f||occDeep names a
  |ELet ty v b=>occDeep names ty||occDeep names v||occDeep names b
  |EProj _ _ e=>occDeep names e
  |_=>false end.
Lemma instantiate:forall e names v k,occDeep names e=false->occDeep names v=false->occDeep names(instantiate1 e v k)=false.
Proof.
  induction e;intros names v k he hv;cbn[instantiate1 occDeep]in *;try reflexivity;try exact he.
  - destruct(n =? k);[exact hv|destruct(k <? n);reflexivity].
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[hab hc];apply orb_false_iff in hab as[ha hb];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - apply IHe;assumption.
Qed.
Lemma abstract:forall e names i k,occDeep names e=false->occDeep names(abstract1 e i k)=false.
Proof.
  induction e;intros names i k he;cbn[abstract1 occDeep]in *;try reflexivity;try exact he.
  - destruct(n =? i);[reflexivity|exact he].
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[hab hc];apply orb_false_iff in hab as[ha hb];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - apply IHe;assumption.
Qed.
Lemma levels:forall e names ks us,occDeep names(instantiateLevels ks us e)=occDeep names e.
Proof.
  induction e;intros;cbn[instantiateLevels occDeep];try reflexivity;try rewrite IHe;try rewrite IHe1;try rewrite IHe2;try rewrite IHe3;reflexivity.
Qed.
Lemma close:forall e names d k,occDeep names e=false->occDeep names(closeN d k e)=false.
Proof.
  induction e;intros names d k he;cbn[closeN occDeep]in *;try reflexivity;try exact he.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[hab hc];apply orb_false_iff in hab as[ha hb];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - apply IHe;assumption.
Qed.
Lemma app_args:forall e names,occDeep names e=false->forall a,In a(getAppArgs e)->occDeep names a=false.
Proof.
  induction e;intros names he a member;try contradiction.
  cbn[getAppArgs]in member;apply in_app_iff in member as[member|[<-|[]]];
    apply orb_false_iff in he as[hf hx];[exact(IHe1 names hf a member)|exact hx].
Qed.
Lemma app_head:forall e names,occDeep names e=false->occDeep names(getAppFn e)=false.
Proof. induction e;intros names he;try exact he;apply orb_false_iff in he as[ha hb];exact(IHe1 names ha). Qed.
Lemma apps:forall args names f,occDeep names f=false->Forall(fun a=>occDeep names a=false)args->occDeep names(mkAppN f args)=false.
Proof.
  induction args;intros names f hf ha;[exact hf|inversion ha;subst;cbn[mkAppN];apply IHargs;[cbn[occDeep];rewrite hf,H1;reflexivity|exact H2]].
Qed.
Lemma nest_zero:forall e names,occDeep names e=false->nestOcc names 0 0 e=false.
Proof.
  induction e;intros names he;cbn[occDeep nestOcc]in *;try reflexivity;try exact he.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[hab hc];apply orb_false_iff in hab as[ha hb];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - exact(IHe names he).
Qed.
Lemma replace_fvars:forall e names f,(forall i x,f i=Some x->occDeep names x=false)->
  occDeep names e=false->occDeep names(replaceFVars f e)=false.
Proof.
  induction e;intros names f image he;cbn[replaceFVars occDeep]in *;try reflexivity;try exact he.
  - destruct(f n)as[x|]eqn:hx;[exact(image n x hx)|exact he].
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[hab hc];apply orb_false_iff in hab as[ha hb];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - apply IHe;assumption.
Qed.
Lemma inst_pis:forall args names e out,Forall(fun a=>occDeep names a=false)args->occDeep names e=false->
  instPisWith args e=Some out->occDeep names out=false.
Proof.
  induction args;intros names e out ha he run;[inversion run;subst;exact he|].
  destruct e;try discriminate;cbn[instPisWith]in run;inversion ha;subst.
  apply orb_false_iff in he as[hdom hbody];eapply IHargs;[eassumption|apply instantiate;[exact hbody|eassumption]|exact run].
Qed.
Lemma resolved:forall e env names,(forall n,In n names->Env_find env n=None)->constsResolve env e=true->occDeep names e=false.
Proof.
  induction e;intros env names fresh he;cbn[constsResolve occDeep]in *;try reflexivity.
  - exact(IHe env names fresh he).
  - destruct(Name_mem n names)eqn:member;[|reflexivity].
    unfold BlockInstallation.resolved in he;rewrite(fresh n(proj1(FormerCheckFacts.name_mem_true _ _)member))in he;discriminate.
  - apply andb_true_iff in he as[ha hb];rewrite(IHe1 env names fresh ha),(IHe2 env names fresh hb);reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite(IHe1 env names fresh ha),(IHe2 env names fresh hb);reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite(IHe1 env names fresh ha),(IHe2 env names fresh hb);reflexivity.
  - apply andb_true_iff in he as[hab hc];apply andb_true_iff in hab as[ha hb];rewrite(IHe1 env names fresh ha),(IHe2 env names fresh hb),(IHe3 env names fresh hc);reflexivity.
  - apply andb_true_iff in he as[hn hx];exact(IHe env names fresh hx).
Qed.
End MemberNameSyntax.
Print Assumptions MemberNameSyntax.resolved.
