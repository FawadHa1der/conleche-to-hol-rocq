(** Full block-positivity lookup correspondence, including the context
    constructor's representation map and the outside-class seed walk. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecCheck
  NestLookupContext NestLookupWalk CachedState CachedBlockErasure CachedMappedErasure.
Import ListNotations.
Unset Implicit Arguments.
Module NestLookupBlock.
Import BlockInstallation BlockPositivity NestLookupContext CachedMappedErasure.
Module B:=InductiveBlocks.
Definition mapContext find(q:NestCtx*list Expr):= (withFind(fst q)find,snd q).
Lemma restore:forall ctx,withFind ctx(ctxFind ctx)=ctx.
Proof. intros[];reflexivity. Qed.
Theorem context:forall f g,(forall n,f n=g n)->forall p cvs,
  blockNestCtx p cvs f=mapR(mapContext f)(blockNestCtx p cvs g).
Proof.
  intros f g he p cvs;unfold blockNestCtx,mapR.
  destruct(hd_error cvs)as[cv|];cbn[unwrap bind ret];[|reflexivity].
  destruct(openPisAtFvars(B.bs_nP p)(cv_type cv)0)as[[ps tail]|];cbn[unwrap bind ret fst snd];[|reflexivity].
  set(ctx:=mkNestCtx(B.memberNames p)(B.blockLps p)(B.bs_nP p)(B.nIdxs p)ps(B.bs_resSort p)g).
  change((holes<-unwrap Internal MissingHole(nestHoles(withFind ctx f));;ret(withFind ctx f,holes))=
    bind(holes<-unwrap Internal MissingHole(nestHoles(withFind ctx g));;ret(withFind ctx g,holes))
      (fun q=>ret(mapContext f q))).
  rewrite(NestLookupContext.holes ctx f g he).
  destruct(nestHoles(withFind ctx g));reflexivity.
Qed.
Lemma sorts:forall o env ctx f g cs os,
  checkAbsCtorSorts o env(withFind ctx f)cs os=checkAbsCtorSorts o env(withFind ctx g)cs os.
Proof.
  intros o env ctx f g cs;induction cs;intros[|x os];cbn[checkAbsCtorSorts];try reflexivity.
  apply binds;[reflexivity|intro];apply binds;[reflexivity|intro];apply binds;[reflexivity|intro;apply IHcs].
Qed.
Lemma all_sorts:forall o env ctx f g css oss,
  checkAbsCtorSortsAll o env(withFind ctx f)css oss=checkAbsCtorSortsAll o env(withFind ctx g)css oss.
Proof.
  intros o env ctx f g css;induction css;intros[|os oss];cbn[checkAbsCtorSortsAll];try reflexivity.
  apply binds;[apply sorts|intro;apply IHcss].
Qed.
Lemma context_find:forall p cvs g ctx holes,blockNestCtx p cvs g=ret(ctx,holes)->ctxFind ctx=g.
Proof.
  intros p cvs g ctx holes hr;unfold blockNestCtx in hr.
  apply bind_ok in hr as[cv[hc hr]];apply bind_ok in hr as[[ps tail][hp hr]];
    apply bind_ok in hr as[hs[hh hr]];inversion hr;reflexivity.
Qed.
Theorem block:forall o env f g,(forall n,f n=g n)->forall p cvs css,
  checkBlockPositivity o env f p cvs css=checkBlockPositivity o env g p cvs css.
Proof.
  intros o env f g he p cvs css;unfold checkBlockPositivity;rewrite(context f g he).
  unfold mapR;destruct(blockNestCtx p cvs g)as[err|[ctx holes]]eqn:hr;cbn[bind ret mapContext fst snd];[reflexivity|].
  assert(hrestore:withFind ctx g=ctx).
  { rewrite <-(context_find p cvs g ctx holes hr);apply restore. }
  assert(hbody:forall c,
    (nestUniform(withFind c f)css;;r<-nestRoot o env(withFind c f)holes css emptyState;;
      checkAbsCtorSortsAll o env(withFind c f)css(fst r);;
      ret(map(map fst)(fst r),(map(map snd)(fst r),snd r)))=
    (nestUniform(withFind c g)css;;r<-nestRoot o env(withFind c g)holes css emptyState;;
      checkAbsCtorSortsAll o env(withFind c g)css(fst r);;
      ret(map(map fst)(fst r),(map(map snd)(fst r),snd r)))).
  { intro c;apply binds;[reflexivity|intro];apply binds;[apply NestLookupWalk.root;exact he|intro r].
    apply binds;[apply all_sorts|intro;reflexivity]. }
  specialize(hbody ctx);rewrite hrestore in hbody;exact hbody.
Qed.
Theorem seeds:forall o env ctx f g,(forall n,f n=g n)->forall holes ms st,
  nestSeeds o env(withFind ctx f)(GeneratedRecursorCheck.classSeeds(withFind ctx f)holes ms)st=
  nestSeeds o env(withFind ctx g)(GeneratedRecursorCheck.classSeeds(withFind ctx g)holes ms)st.
Proof. intros;apply NestLookupWalk.seeds;assumption. Qed.
End NestLookupBlock.
Print Assumptions NestLookupBlock.block.
