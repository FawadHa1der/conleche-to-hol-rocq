(** Successful source former validation -> the actual named LFP model.
    All telescope shapes, freshness and universe agreement come from the
    executed checks. The remaining checker premise is closed-type semantic
    soundness, not a caller-provided inductive model or membership theorem. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockHoleFacts FlatBlockAccess
  FormerCheckFacts FormerBlockInstall EnvironmentGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedFormerInstallation.
Import BlockInstallation BlockPositivity.
Section Accepted.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ops:CheckerOps)(p:InductiveBlocks.BlockShape)(isRec:bool)
  (env':Env)(cvs:list ConstantVal)(p':InductiveBlocks.BlockShape)(ctx:NestCtx)(find:Name->option ConstantInfo)(holes:list Expr)
  (isorts:nat->Level)(data:nat->list FlatBlockAccessibility.CtorDatum).
Hypothesis accepted:checkBlockInds ops env p isRec=ret(env',(cvs,p')).
Hypothesis unique:Name_nodup(InductiveBlocks.memberNames p)=true.
Hypothesis context_run:blockNestCtx p' cvs find=ret(ctx,holes).
Hypothesis closed_type_sound:forall cv,checkConstantVal ops env cv=ret tt->forall phi rho,
  WellDenoted(em_cval model)env phi rho(cv_type cv) /\ IsTy(interp(em_cval model)env phi rho(cv_type cv)).
Definition memberCV i:=nth i cvs InductiveBlocks.defaultCV.
Definition parameters i:=FormerCheckFacts.parameters(InductiveBlocks.bs_nP p)(memberCV i).
Definition indices i:=FormerCheckFacts.indices(InductiveBlocks.bs_nP p)(memberCV i).
Definition sorts i:=FormerCheckFacts.sort(memberCV i).
Lemma context_sort:ctxSort ctx=InductiveBlocks.bs_resSort p'.
Proof.
  pose proof context_run as hc;unfold blockNestCtx in hc.
  apply bind_ok in hc as[cv[hcv hc]];apply bind_ok in hc as[[ps tail][hp hc]];apply bind_ok in hc as[hs[hh hc]];
    inversion hc;reflexivity.
Qed.
Lemma names:map cv_name cvs=ctxNames ctx.
Proof.
  destruct(FormerCheckFacts.checkBlockInds_items ops env p isRec env' cvs p' accepted)as[hn[hm rest]].
  rewrite(proj1(BlockHoleFacts.blockNestCtx_shapes p' cvs find ctx holes context_run));unfold InductiveBlocks.memberNames;rewrite hm;exact hn.
Qed.
Lemma freshness:FormerBlockInstallation.FreshList env cvs.
Proof.
  destruct(FormerCheckFacts.checkBlockInds_items ops env p isRec env' cvs p' accepted)as[hn[hm[hp hi]]].
  split;[rewrite hn;apply FormerCheckFacts.name_nodup_true;exact unique|].
  intros cv hc;apply In_nth_error in hc as[j hj];destruct(hi j cv hj)as[ms[hms[hr hs]]].
  exact(proj1(checkConstantVal_inv ops env cv(proj1(proj2(proj2(checkBlockTele_shape ops env _ ms cv _ hr)))))).
Qed.
Lemma valid:forall j cv,nth_error cvs j=Some cv->
  FormerBlockInstallation.Former C M H env model ops ctx indices parameters sorts j cv.
Proof.
  intros j cv hj;destruct(FormerCheckFacts.checkBlockInds_items ops env p isRec env' cvs p' accepted)as[hn[hm[hp hi]]].
  destruct(hi j cv hj)as[ms[hms[hr hs]]].
  assert(hcv:memberCV j=cv)by(unfold memberCV;exact(nth_error_nth cvs j InductiveBlocks.defaultCV hj)).
  assert(hcheck:checkConstantVal ops env cv=ret tt)by(exact(proj1(proj2(proj2(checkBlockTele_shape ops env _ ms cv _ hr))))).
  constructor.
  - rewrite <-names,length_map;apply nth_error_Some;rewrite hj;discriminate.
  - exact hcheck.
  - unfold parameters,indices,sorts;rewrite hcv;exact(proj2(proj2(FormerCheckFacts.checkBlockTele_telescope ops env _ ms cv _ hr))).
  - intro phi;unfold sorts;rewrite hcv,context_sort;apply hs.
  - exact(closed_type_sound cv hcheck).
Qed.
Lemma output_env:env'=InductiveBlocks.consBlockInds p' isRec cvs 0 env.
Proof.
  destruct(FormerCheckFacts.checkBlockInds_runs ops env p isRec env' cvs p' accepted)as[ms[members[cv[s[qs[hm[ht[hqs[ha[hcs[hp he]]]]]]]]]]];exact he.
Qed.
Definition installed:
  {out:EnvModel env' & EnvironmentGrowth.Grows env(em_cval model)env'(em_cval out) /\
    forall j cv,nth_error cvs j=Some cv->
      Env_find env'(cv_name cv)=Some(CIInd cv(InductiveBlocks.blockCapsAt p' j isRec)) /\
      forall phi,em_cval out(cv_name cv)phi=
        FormerBlockInstallation.value C M H env model ctx isorts indices data parameters j phi}.
Proof.
  rewrite output_env.
  exact(FormerBlockInstallation.install C M H env model ops ctx isorts indices data parameters sorts p' isRec cvs 0 env model
    (EnvironmentGrowth.grows_refl env(em_cval model))freshness valid).
Defined.
End Accepted.
End AcceptedFormerInstallation.
Print Assumptions AcceptedFormerInstallation.installed.
