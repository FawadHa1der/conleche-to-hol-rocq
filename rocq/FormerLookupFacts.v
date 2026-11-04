(** Exact installed former lookups, independent of semantic model
    construction. The temporary context refers to the actual returned
    former declarations at their source member indices. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity FormerCheckFacts BlockHoleFacts.
Import ListNotations.
Unset Implicit Arguments.
Module FormerLookupFacts.
Import BlockInstallation BlockPositivity.
Lemma other:forall cvs p isRec start env name,~In name(map cv_name cvs)->
  Env_find(InductiveBlocks.consBlockInds p isRec cvs start env)name=Env_find env name.
Proof.
  induction cvs as[|cv cvs ih];intros p isRec start env name hn;[reflexivity|].
  cbn[InductiveBlocks.consBlockInds];rewrite ih by(intro hh;apply hn;right;exact hh).
  change((if Name_eqb(cv_name cv)name then Some(CIInd cv(InductiveBlocks.blockCapsAt p start isRec))else Env_find env name)=Env_find env name).
  assert(he:Name_eqb(cv_name cv)name=false)by(apply Name_eqb_neq;intro he;apply hn;left;exact he).
  rewrite he;reflexivity.
Qed.
Theorem lookup:forall cvs p isRec start env,NoDup(map cv_name cvs)->forall j cv,nth_error cvs j=Some cv->
  Env_find(InductiveBlocks.consBlockInds p isRec cvs start env)(cv_name cv)=Some(CIInd cv(InductiveBlocks.blockCapsAt p(start+j)isRec)).
Proof.
  induction cvs as[|a cvs ih];intros p isRec start env hu[|j]cv hj;try discriminate.
  - inversion hj;subst cv;apply NoDup_cons_iff in hu as[ha hu];cbn[InductiveBlocks.consBlockInds].
    rewrite other by exact ha;replace(start+0)with start by lia.
    change((if Name_eqb(cv_name a)(cv_name a)then Some(CIInd a(InductiveBlocks.blockCapsAt p start isRec))else Env_find env(cv_name a))=Some(CIInd a(InductiveBlocks.blockCapsAt p start isRec)));
      rewrite Name_eqb_refl;reflexivity.
  - apply NoDup_cons_iff in hu as[ha hu];cbn[InductiveBlocks.consBlockInds];replace(start+S j)with(S start+j)by lia;apply ih;assumption.
Qed.
Lemma context_find:forall p cvs find ctx holes,blockNestCtx p cvs find=ret(ctx,holes)->ctxFind ctx=find.
Proof.
  intros p cvs find ctx holes hr;unfold blockNestCtx in hr;apply bind_ok in hr as[cv[hcv hr]];
    apply bind_ok in hr as[[ps tail][hp hr]];apply bind_ok in hr as[hs[hh hr]];inversion hr;reflexivity.
Qed.
Theorem names:forall ops env rawp isRec env' cvs p ctx holes,
  checkBlockInds ops env rawp isRec=ret(env',(cvs,p))->blockNestCtx p cvs(Env_find env')=ret(ctx,holes)->
  map cv_name cvs=ctxNames ctx.
Proof.
  intros ops env rawp isRec env' cvs p ctx holes hr hc;
    destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ hr)as[hn[hm rest]].
  rewrite(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ hc));unfold InductiveBlocks.memberNames in *;rewrite hm;exact hn.
Qed.
Theorem member:forall ops env rawp isRec env' cvs p ctx holes,
  checkBlockInds ops env rawp isRec=ret(env',(cvs,p))->blockNestCtx p cvs(Env_find env')=ret(ctx,holes)->NoDup(ctxNames ctx)->
  forall j cv info,j<length(ctxNames ctx)->ctxFind ctx(nth j(ctxNames ctx)NAnon)=Some(CIInd cv info)->nth_error cvs j=Some cv.
Proof.
  intros ops env rawp isRec env' cvs p ctx holes hr hc hu j cv info hj hf.
  pose proof(names _ _ _ _ _ _ _ _ _ hr hc)as hn.
  assert(hj':j<length cvs)by(rewrite <-hn,length_map in hj;exact hj).
  pose proof(nth_error_nth' cvs InductiveBlocks.defaultCV hj')as hcv.
  set(cv':=nth j cvs InductiveBlocks.defaultCV)in *.
  assert(hname:cv_name cv'=nth j(ctxNames ctx)NAnon).
  { assert(hmap:nth_error(ctxNames ctx)j=Some(cv_name cv'))by(rewrite <-hn,nth_error_map,hcv;reflexivity).
    symmetry;exact(nth_error_nth _ _ _ hmap). }
  destruct(FormerCheckFacts.checkBlockInds_runs _ _ _ _ _ _ _ hr)as[ms[members[a[s[qs[hm[ha[hqs[hag[hcs[hp he]]]]]]]]]]].
  pose proof(lookup cvs p isRec 0 env ltac:(rewrite hn;exact hu)j cv' hcv)as hl.
  rewrite <-he,hname in hl;rewrite(context_find _ _ _ _ _ hc)in hf;rewrite hf in hl;inversion hl;subst cv';exact hcv.
Qed.
End FormerLookupFacts.
Print Assumptions FormerLookupFacts.member.
