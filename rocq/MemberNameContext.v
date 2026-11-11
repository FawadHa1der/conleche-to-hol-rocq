(** Fresh former names are absent from the actual opened parameter and
    member-hole annotations. This uses checked old former signatures and
    exact temporary lookup provenance, including mutual/indexed blocks. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity FormerCheckFacts
  FormerLookupFacts BlockHoleFacts AcceptedNameContext MemberNameSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module MemberNameContext.
Import BlockInstallation BlockPositivity MemberNameSyntax.
Lemma opened:forall n e i ps tail names,openPisAtFvars n e i=Some(ps,tail)->occDeep names e=false->
  Forall(fun x=>occDeep names x=false)ps/\occDeep names tail=false.
Proof.
  induction n;intros e i ps tail names run free.
  - inversion run;subst;split;[constructor|exact free].
  - destruct e;try discriminate;cbn[openPisAtFvars]in run.
    destruct(openPisAtFvars n(instantiate1 e2(EFVar i e1)0)(S i))as[[xs rest]|]eqn:step;try discriminate.
    inversion run;subst;apply orb_false_iff in free as[domain body].
    destruct(IHn _ _ _ _ names step(MemberNameSyntax.instantiate e2 names(EFVar i e1)0 body domain))as[fields residual].
    split;[constructor;[exact domain|exact fields]|exact residual].
Qed.
Lemma hole_entry:forall ctx holes,nestHoles ctx=Some holes->forall j x,nth_error holes j=Some x->
  exists cv info ty,j<length(ctxNames ctx)/\ctxFind ctx(nth j(ctxNames ctx)NAnon)=Some(CIInd cv info)/\
    instPisWith(ctxParams ctx)(cv_type cv)=Some ty/\x=EFVar(ctxNumParams ctx+j)ty.
Proof.
  intros ctx holes hr j x hx;unfold nestHoles in hr;destruct(BlockHoleFacts.optionMapM_nth _ _ _ _ _ hr)as[hl hi];rewrite length_seq in hl.
  assert(hj:j<length(ctxNames ctx))by(rewrite <-hl;apply nth_error_Some;rewrite hx;discriminate).
  assert(hseq:nth_error(seq 0(length(ctxNames ctx)))j=Some j).
  { rewrite nth_error_seq;assert(hb:(j <? length(ctxNames ctx))=true)by(apply Nat.ltb_lt;exact hj);rewrite hb;reflexivity. }
  destruct(hi j j hseq)as[y[hy hf]];rewrite hx in hy;inversion hy;subst y.
  destruct(ctxFind ctx(nth j(ctxNames ctx)NAnon))as[ci|]eqn:hfind;try discriminate;
    destruct ci as[cv|cv value hint|cv|cv info|cv np nf|cv mi rp rules];try discriminate.
  destruct(instPisWith(ctxParams ctx)(cv_type cv))as[ty|]eqn:ht;try discriminate;inversion hf;subst x.
  exists cv,info,ty;repeat split;assumption||reflexivity.
Qed.
Section Accepted.
Variables(ops:CheckerOps)(env0 env1:Env)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)
  (cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr).
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Lemma fresh:forall name,In name(ctxNames ctx)->Env_find env0 name=None.
Proof.
  intros name member;rewrite <-(AcceptedNameContext.names _ _ _ _ _ _ _ _ _ accepted context_run)in member.
  apply in_map_iff in member as[cv[<- inside]].
  exact(proj1(checkConstantVal_inv _ _ _(AcceptedNameContext.stored _ _ _ _ _ _ _ accepted cv inside))).
Qed.
Lemma former:forall cv,In cv cvs->occDeep(ctxNames ctx)(cv_type cv)=false.
Proof.
  intros cv member;apply(MemberNameSyntax.resolved _ env0 _ fresh).
  eapply AcceptedNameContext.checked;exact(AcceptedNameContext.stored _ _ _ _ _ _ _ accepted cv member).
Qed.
Theorem parameters:Forall(fun x=>occDeep(ctxNames ctx)x=false)(ctxParams ctx).
Proof.
  pose proof context_run as hr;unfold blockNestCtx in hr;apply bind_ok in hr as[cv[hcv hr]];
    apply bind_ok in hr as[[ps tail][hp hr]];apply bind_ok in hr as[hs[hh hr]].
  apply unwrap_ok in hcv,hp;assert(hin:In cv cvs)by(destruct cvs;[discriminate|inversion hcv;left;reflexivity]).
  pose proof(proj1(opened _ _ _ _ _ (ctxNames ctx)hp(former cv hin)))as free.
  inversion hr;subst;exact free.
Qed.
Theorem members:Forall(fun x=>occDeep(ctxNames ctx)x=false)holes.
Proof.
  apply Forall_forall;intros x member;apply In_nth_error in member as[j selected].
  destruct(hole_entry ctx holes(proj2(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))))j x selected)
    as[cv[info[ty[bound[lookup[specialize ->]]]]]].
  cbn[occDeep];eapply MemberNameSyntax.inst_pis;[exact parameters| |exact specialize].
  apply former;eapply nth_error_In;exact(FormerLookupFacts.member _ _ _ _ _ _ _ _ _ accepted context_run unique j cv info bound lookup).
Qed.
Theorem images:Forall(fun x=>occDeep(ctxNames ctx)x=false)(ctxParams ctx++holes).
Proof. apply Forall_app;split;[exact parameters|exact members]. Qed.
End Accepted.
End MemberNameContext.
Print Assumptions MemberNameContext.images.
