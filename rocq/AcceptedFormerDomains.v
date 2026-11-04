(** The generated own-class former type is the exact accepted member
    declaration. Its original parameter/index telescopes and index count
    are recovered from the actual former loop, including refined blocks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  FormerCheckFacts AcceptedParameterFit FlatConstructorInstall ClassOwnMetadata BlockHoleFacts.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedFormerDomains.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem map_runs:forall A B(f:A->Result B)xs ys,resultMapM f xs=ret ys->
  length ys=length xs /\ forall i x,nth_error xs i=Some x->exists y,nth_error ys i=Some y /\ f x=ret y.
Proof.
  intros A B f xs;induction xs;intros ys hr;cbn[resultMapM]in hr.
  - inversion hr;subst;split;[reflexivity|intros[|i]x hx;discriminate].
  - apply bind_ok in hr as[y[hy hr]];apply bind_ok in hr as[rest[ht hr]];inversion hr;subst ys.
    destruct(IHxs rest ht)as[hlen hrows];split;[cbn[length];lia|].
    intros[|i]x hx;cbn[nth_error]in hx|-*;[inversion hx;subst;exists y;auto|exact(hrows i x hx)].
Qed.
Theorem own_type:forall env cvs ms tys,resultMapM(classFormerTy env cvs)ms=ret tys->
  forall c m cv,majorMember(nth c ms defaultMajor)=Some m->nth_error cvs m=Some cv->nth c tys defaultExpr=cv_type cv.
Proof.
  intros env cvs ms tys hr c m cv hm hc.
  assert(hcb:c<length ms).
  { destruct(Nat.lt_ge_cases c(length ms));[assumption|rewrite nth_overflow in hm by assumption;discriminate]. }
  destruct(proj2(map_runs _ _ _ _ _ hr)c _ (nth_error_nth' ms defaultMajor hcb))as[ty[ht hread]].
  unfold classFormerTy in hread;rewrite hm,(nth_error_nth _ _ InductiveBlocks.defaultCV hc)in hread;inversion hread;subst ty.
  exact(nth_error_nth _ _ defaultExpr ht).
Qed.
Theorem own_telescope:forall ops initialenv rawp isRec env cvs p,
  checkBlockInds ops initialenv rawp isRec=ret(env,(cvs,p))->
  forall find ctx holes,blockNestCtx p cvs find=ret(ctx,holes)->
  forall ctors ms,Forall(ClassOwnMetadata.Own p ctors(ctxParams ctx))ms->
  forall c m cv,majorMember(nth c ms defaultMajor)=Some m->nth_error cvs m=Some cv->
  exists s,
  fvarRange(cv_type cv)=0 /\ bvarBound(cv_type cv)=0 /\
  majorNumIndices(nth c ms defaultMajor)=length(FormerCheckFacts.indices(ctxNumParams ctx)cv) /\
  InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type cv)=Some(FormerCheckFacts.parameters(ctxNumParams ctx)cv,
    InductiveBlocks.mkPis(FormerCheckFacts.indices(ctxNumParams ctx)cv)(ESort s)) /\
  InductiveBlocks.stripPis(majorNumIndices(nth c ms defaultMajor))
    (InductiveBlocks.mkPis(FormerCheckFacts.indices(ctxNumParams ctx)cv)(ESort s))=
    Some(FormerCheckFacts.indices(ctxNumParams ctx)cv,ESort s).
Proof.
  intros ops initialenv rawp isRec env cvs p hb find ctx holes hctx ctors ms ho c m cv hm hc.
  destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ hb)as[hnames[hmembers[hnp hitems]]].
  destruct(hitems m cv hc)as[member[hmember[ht hsort]]].
  assert(hnp':ctxNumParams ctx=InductiveBlocks.bs_nP rawp).
  { rewrite(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ hctx))));exact hnp. }
  assert(hcb:c<length ms).
  { destruct(Nat.lt_ge_cases c(length ms));[assumption|rewrite nth_overflow in hm by assumption;discriminate]. }
  rewrite Forall_forall in ho;specialize(ho _ (nth_In ms defaultMajor hcb)m hm).
  destruct ho as[_[_[_[_[hni _]]]]].
  rewrite hmembers,(nth_error_nth _ _ InductiveBlocks.defaultMember hmember)in hni.
  destruct(FlatConstructorInstallation.checkConstantVal_scope _ _ _(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ ht)))))as[hf hbound].
  destruct(FormerCheckFacts.checkBlockTele_telescope _ _ _ _ _ _ ht)as[hlen[hindex hty]].
  exists(FormerCheckFacts.sort cv);rewrite hnp';split;[exact hf|split;[exact hbound|split;[lia|split]]].
  - exact(AcceptedParameterFit.stored_parameters _ _ _ _ _ _ ht).
  - rewrite hni,<-hindex;apply AcceptedParameterFit.strip_mkPis.
Qed.
End AcceptedFormerDomains.
Print Assumptions AcceptedFormerDomains.own_telescope.
