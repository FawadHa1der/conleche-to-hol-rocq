(** Raw support of the parameter/member-hole context is derived from
    checked stored former declarations. The new environment preserves old
    lookups; any new stored type reads only the preceding environment. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity FormerCheckFacts FormerLookupFacts
  OpenSyntaxFacts BlockHoleFacts ResolvedReading CrestNameSupport.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedNameContext.
Import BlockInstallation BlockPositivity.
Lemma checked:forall ops env cv,checkConstantVal ops env cv=ret tt->constsResolve env(cv_type cv)=true.
Proof. intros ops env cv hr;destruct(checkConstantVal_inv _ _ _ hr)as[_[_[_[_[_[_[hs rest]]]]]]];exact hs. Qed.
Section Context.
Variables(ops:CheckerOps)(env0 env1:Env)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)
  (cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr).
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Lemma output:env1=InductiveBlocks.consBlockInds p isRec cvs 0 env0.
Proof.
  destruct(FormerCheckFacts.checkBlockInds_runs _ _ _ _ _ _ _ accepted)as[ms[members[cv[s[qs[h1[h2[h3[h4[h5[h6 h7]]]]]]]]]]];exact h7.
Qed.
Lemma names:map cv_name cvs=ctxNames ctx.
Proof. exact(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ accepted context_run). Qed.
Lemma stored:forall cv,In cv cvs->checkConstantVal ops env0 cv=ret tt.
Proof.
  intros cv hc;apply In_nth_error in hc as[j hj].
  destruct(proj2(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ accepted)))j cv hj)as[ms[hms[ht hs]]].
  exact(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ ht)))).
Qed.
Theorem back:forall name,Name_mem name(ctxNames ctx)=false->Env_find env1 name=Env_find env0 name.
Proof.
  intros name hn;rewrite output;apply FormerLookupFacts.other;rewrite names;intro hi.
  apply FormerCheckFacts.name_mem_true in hi;congruence.
Qed.
Theorem growth:ResolvedReading.LookupExt env0 env1.
Proof.
  intros name ci hc;rewrite output;rewrite FormerLookupFacts.other;[exact hc|].
  intro hin;apply in_map_iff in hin as[cv[he hi]];subst name.
  pose proof(proj1(checkConstantVal_inv _ _ _(stored cv hi)))as hf;congruence.
Qed.
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis old_types:forall name ci,Env_find env0 name=Some ci->constsResolve env0(cv_type(toConstantVal ci))=true.
Theorem types:forall name ci,Env_find env1 name=Some ci->constsResolve env1(cv_type(toConstantVal ci))=true.
Proof.
  intros name ci hc;apply(ResolvedReading.constsResolve_extend _ _ growth).
  destruct(Name_mem name(ctxNames ctx))eqn:hn.
  - apply FormerCheckFacts.name_mem_true in hn;rewrite <-names in hn;apply in_map_iff in hn as[cv[he hi]];subst name.
    apply In_nth_error in hi as[j hj].
    pose proof(FormerLookupFacts.lookup cvs p isRec 0 env0 ltac:(rewrite names;exact unique)j cv hj)as hf.
    rewrite <-output,hc in hf;inversion hf;subst ci;cbn[toConstantVal];eapply checked;apply stored;eapply nth_error_In;exact hj.
  - rewrite(back name hn)in hc;exact(old_types name ci hc).
Qed.
Theorem parameters:forallb(constsResolve env1)(ctxParams ctx)=true.
Proof.
  pose proof context_run as hr;unfold blockNestCtx in hr;apply bind_ok in hr as[cv[hcv hr]];
    apply bind_ok in hr as[[ps tail][hp hr]];apply bind_ok in hr as[hs[hh hr]].
  apply unwrap_ok in hcv,hp;assert(hin:In cv cvs)by(destruct cvs;[discriminate|inversion hcv;left;reflexivity]).
  assert(ht:constsResolve env1(cv_type cv)=true)by(apply(ResolvedReading.constsResolve_extend _ _ growth);eapply checked;apply stored;exact hin).
  pose proof(proj1(OpenSyntaxFacts.openPisAtFvars_resolves _ _ _ _ _ _ ht hp))as hps.
  inversion hr;subst;apply forallb_forall;exact hps.
Qed.
Theorem images:forallb(constsResolve env1)(ctxParams ctx++holes)=true.
Proof.
  rewrite forallb_app,parameters;cbn[andb];apply(CrestNameSupport.holes env1 ctx holes).
  - exact(proj2(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))))).
  - exact parameters.
  - intros n cv caps hc;apply(types n(CIInd cv caps));rewrite(FormerLookupFacts.context_find p cvs(Env_find env1)ctx holes context_run)in hc;exact hc.
Qed.
End Context.
End AcceptedNameContext.
Print Assumptions AcceptedNameContext.images.
