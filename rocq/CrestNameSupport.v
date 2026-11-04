(** Raw lookup support through the exact source constructor replacements.
    These lemmas include free-variable annotations, allowing the raw
    normalization invariant to apply to the resulting crest. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity OpenSyntaxFacts BlockHoleFacts.
Import ListNotations.
Unset Implicit Arguments.
Module CrestNameSupport.
Import BlockInstallation BlockPositivity.
Lemma levels:forall e env ks us,constsResolve env(instantiateLevels ks us e)=constsResolve env e.
Proof.
  induction e;intros;cbn[instantiateLevels constsResolve];try reflexivity;try rewrite IHe;try rewrite IHe1,IHe2;try rewrite IHe3;reflexivity.
Qed.
Lemma instPis:forall args env e tail,instPisWith args e=Some tail->
  constsResolve env e=true->forallb(constsResolve env)args=true->constsResolve env tail=true.
Proof.
  induction args as[|a args ih];intros env e tail hr he ha;[inversion hr;subst;exact he|].
  destruct e;try discriminate;cbn[instPisWith]in hr;cbn[constsResolve]in he;cbn[forallb]in ha.
  apply andb_true_iff in he as[hd hb];apply andb_true_iff in ha as[ha hs].
  eapply ih;[exact hr|apply OpenSyntaxFacts.instantiate1_resolves;assumption|exact hs].
Qed.
Lemma appHole_support:forall f env b n e h,appHole f b n e=Some h->
  (forall c us v,f c us=Some v->constsResolve env v=true)->constsResolve env h=true.
Proof.
  intros f env b n e h hr hf;unfold appHole in hr;destruct(phApp b e n)as[[c us]|]eqn:hh;try discriminate;exact(hf c us h hr).
Qed.
Lemma replaceApps_support:forall e env f b n,
  (forall c us v,f c us=Some v->constsResolve env v=true)->constsResolve env e=true->
  constsResolve env(replaceApps f b n e)=true.
Proof.
  induction e;intros env f b width hf he;cbn[replaceApps constsResolve]in *;try reflexivity;try exact he.
  - destruct(appHole f b width(EConst n l))as[h|]eqn:hh;[eapply appHole_support;eassumption|exact he].
  - destruct(appHole f b width(EApp e1 e2))as[h|]eqn:hh;[eapply appHole_support;eassumption|].
    cbn[constsResolve];apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[hab hc];apply andb_true_iff in hab as[ha hb];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - apply andb_true_iff in he as[hn ha];rewrite hn,IHe by assumption;reflexivity.
Qed.
Lemma replaceFVars_support:forall e env f,
  (forall i v,f i=Some v->constsResolve env v=true)->constsResolve env e=true->constsResolve env(replaceFVars f e)=true.
Proof.
  induction e;intros env f hf he;cbn[replaceFVars constsResolve]in *;try reflexivity;try exact he.
  - destruct(f n)as[v|]eqn:hv;[exact(hf n v hv)|exact he].
  - apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply andb_true_iff in he as[hab hc];apply andb_true_iff in hab as[ha hb];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - apply andb_true_iff in he as[hn ha];rewrite hn,IHe by assumption;reflexivity.
Qed.
Lemma canonSub:forall env names us np c v e,nestCanonSub names us np c v=Some e->constsResolve env e=true.
Proof.
  intros env names us np c v e hr;unfold nestCanonSub in hr;destruct(InductiveBlocks.levelListEq v us);try discriminate.
  destruct(InductiveBlocks.findNameIdx names c);try discriminate;inversion hr;reflexivity.
Qed.
Lemma keyMap:forall env ds holes,forallb(constsResolve env)(ds++holes)=true->
  forall i e,nestKeyMap ds holes i=Some e->constsResolve env e=true.
Proof.
  intros env ds holes hr i e he;unfold nestKeyMap in he.
  destruct(i <? length ds);apply forallb_forall with(x:=e)in hr;try exact hr;
    apply in_app_iff;[left|right];eapply nth_error_In;exact he.
Qed.
Theorem crest:forall env names us ds holes cty out,nestCrest names us ds holes cty=Some out->
  constsResolve env cty=true->forallb(constsResolve env)(ds++holes)=true->constsResolve env out=true.
Proof.
  intros env names us ds holes cty out hr ht hi;unfold nestCrest,nestCanonCrest in hr.
  destruct(instPisWith(nestPhs(length ds))cty)as[tail|]eqn:hp;try discriminate;inversion hr;subst out.
  apply replaceFVars_support;[exact(keyMap env ds holes hi)|].
  apply replaceApps_support;[apply canonSub|].
  eapply instPis;[exact hp|exact ht|unfold nestPhs;apply forallb_forall;intros x hx;apply in_map_iff in hx as[i[<- hi0]];reflexivity].
Qed.
Lemma holes:forall env ctx hs,nestHoles ctx=Some hs->forallb(constsResolve env)(ctxParams ctx)=true->
  (forall n cv caps,ctxFind ctx n=Some(CIInd cv caps)->constsResolve env(cv_type cv)=true)->
  forallb(constsResolve env)hs=true.
Proof.
  intros env ctx hs hr hp ht;destruct(BlockHoleFacts.optionMapM_nth _ _ _ _ _ hr)as[hl hi].
  apply forallb_forall;intros e he;apply In_nth_error in he as[j hj].
  assert(hj':j<length(seq 0(length(ctxNames ctx))))by(rewrite <-hl;apply nth_error_Some;rewrite hj;discriminate).
  pose proof(nth_error_nth'(seq 0(length(ctxNames ctx)))0 hj')as hn.
  destruct(hi _ _ hn)as[e'[he' hx]];rewrite hj in he';inversion he';subst e'.
  destruct(ctxFind ctx(nth (nth j(seq 0(length(ctxNames ctx)))0)(ctxNames ctx)NAnon))as[ci|]eqn:hc;try discriminate.
  destruct ci;try discriminate.
  match type of hx with context[instPisWith ?args ?ty]=>destruct(instPisWith args ty)as[tail|]eqn:hinst end;try discriminate.
  inversion hx;subst e;cbn[constsResolve];eapply instPis;[exact hinst|eapply ht;exact hc|exact hp].
Qed.
End CrestNameSupport.
Print Assumptions CrestNameSupport.crest.
Print Assumptions CrestNameSupport.holes.
