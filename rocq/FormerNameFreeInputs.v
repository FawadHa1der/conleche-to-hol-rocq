(** Derive every name-free checker input from actual fresh former
    installation and the prior stored-syntax/table/native invariants.
    No normalization or semantic conclusion is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity CoreNative CoreLiterals
  FormerCheckFacts AcceptedNameContext MemberNameSyntax MemberNameContext FormerLiteralSupport
  TemporarySyntaxScopes TemporaryConstructorTargets TemporaryBasisFacts ResolvedReading
  SourceResolveSyntax SourceResolveMajor SourceResolveNative SourceTablePresence BlockProjectionScopes
  SourceNameFreeSyntax SourceNameFreeLiteral SourceNameFreeMajor SourceNameFreeNative.
Import ListNotations.
Unset Implicit Arguments.
Module FormerNameFreeInputs.
Import BlockInstallation BlockPositivity.
Lemma projection_lookup:forall env next,env_tables next=env_tables env->
  ResolvedReading.LookupExt env next->SourceTablePresence.Holds env->forall n i,Env_findProj next n i=Env_findProj env n i.
Proof.
  intros env next tables lookup presence n i;unfold Env_findProj,Env_findTable;rewrite tables.
  destruct(find_table(env_tables env)n)as[tbl|]eqn:found.
  - destruct(presence tbl(BlockProjectionScopes.table_found _ _ _ found))as[ci hc].
    rewrite(SourceTablePresence.table_name _ _ _ found)in hc;rewrite hc,(lookup _ _ hc);reflexivity.
  - destruct(Env_find next n),(Env_find env n);reflexivity.
Qed.
Section Accepted.
Variables(ops:CheckerOps)(env0 env1:Env)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)
  (cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr).
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis old_types:SourceResolveSyntax.Types env0.
Hypothesis old_values:SourceResolveSyntax.Values env0.
Hypothesis old_rules:SourceResolveSyntax.Rules env0.
Hypothesis old_projections:SourceResolveSyntax.Projections env0.
Hypothesis old_heads:SourceResolveMajor.Installed env0.
Hypothesis old_native:SourceResolveNative.Installed env0.
Hypothesis presence:SourceTablePresence.Holds env0.
Local Abbreviation names:=(ctxNames ctx).
Lemma resolved_free:forall n,resolved env0 n=true->Name_mem n names=false.
Proof.
  intros n h;destruct(Name_mem n names)eqn:free;[|reflexivity].
  unfold resolved in h;rewrite(MemberNameContext.fresh _ _ _ _ _ _ _ _ _ accepted context_run n
    (proj1(FormerCheckFacts.name_mem_true _ _)free))in h;discriminate.
Qed.
Lemma expression:forall e,constsResolve env0 e=true->SourceNameFreeSyntax.R names e.
Proof.
  intros e support;exact(MemberNameSyntax.resolved e env0 names
    (MemberNameContext.fresh _ _ _ _ _ _ _ _ _ accepted context_run)support).
Qed.
Lemma types:SourceNameFreeSyntax.Types env1 names.
Proof.
  intros n ci lookup free;apply expression;apply(old_types n ci).
  rewrite(AcceptedNameContext.back _ _ _ _ _ _ _ _ _ accepted context_run n free)in lookup;exact lookup.
Qed.
Lemma values:SourceNameFreeSyntax.Values env1 names.
Proof.
  intros n cv v hint lookup free;apply expression;apply(old_values n cv v hint).
  rewrite(AcceptedNameContext.back _ _ _ _ _ _ _ _ _ accepted context_run n free)in lookup;exact lookup.
Qed.
Lemma rules:SourceNameFreeSyntax.Rules env1 names.
Proof.
  intros n cv mi rp rs lookup free;rewrite(AcceptedNameContext.back _ _ _ _ _ _ _ _ _ accepted context_run n free)in lookup.
  apply Forall_forall;intros rule member;apply expression;exact(proj1(Forall_forall _ _)(old_rules n cv mi rp rs lookup)rule member).
Qed.
Lemma projections:SourceNameFreeSyntax.Projections env1 names.
Proof.
  intros n i entry lookup;apply expression,old_projections with(n:=n)(i:=i).
  rewrite(projection_lookup env0 env1 ltac:(rewrite(AcceptedNameContext.output _ _ _ _ _ _ _ accepted);apply TemporarySyntaxScopes.tables)
    (AcceptedNameContext.growth _ _ _ _ _ _ _ accepted)presence n i)in lookup;exact lookup.
Qed.
Lemma constructors:SourceNameFreeSyntax.Constructors env1 names.
Proof.
  intros n cv np nf lookup;apply resolved_free;unfold resolved.
  rewrite(AcceptedNameContext.output _ _ _ _ _ _ _ accepted)in lookup;apply TemporaryConstructorTargets.constructor_back in lookup.
  rewrite lookup;reflexivity.
Qed.
Lemma heads:SourceNameFreeMajor.Installed env1 names.
Proof.
  intros name cv mi rp rs lookup free rule member eta ctor np nf T us former caps ctor_lookup result former_lookup.
  rewrite(AcceptedNameContext.back _ _ _ _ _ _ _ _ _ accepted context_run name free)in lookup.
  pose proof ctor_lookup as ctor_old;rewrite(AcceptedNameContext.output _ _ _ _ _ _ _ accepted)in ctor_old.
  apply TemporaryConstructorTargets.constructor_back in ctor_old.
  pose proof(TemporaryConstructorTargets.target_old ops env0 env1 rawp p isRec cvs accepted old_types
    _ _ _ _ _ _ ctor_lookup result)as target_resolved.
  pose proof(resolved_free T target_resolved)as target_free.
  rewrite(AcceptedNameContext.back _ _ _ _ _ _ _ _ _ accepted context_run T target_free)in former_lookup.
  apply resolved_free;exact(old_heads name cv mi rp rs lookup rule member eta ctor np nf T us former caps ctor_old result former_lookup).
Qed.
Lemma nat_names:SourceNameFreeLiteral.NatNames env1 names.
Proof.
  intro guard;apply Forall_forall;intros n member;apply resolved_free.
  exact(proj1(forallb_forall _ _)(FormerLiteralSupport.nat_guard_old _ _ _ _ _ _ _ _ _ accepted context_run unique old_types guard)n member).
Qed.
Lemma string_names:SourceNameFreeLiteral.StringNames env1 names.
Proof.
  intro guard;apply Forall_forall;intros n member;apply resolved_free.
  apply(proj1(forallb_forall _ _)(FormerLiteralSupport.str_guard_old _ _ _ _ _ _ _ _ _ accepted context_run unique old_types guard)).
  unfold InductiveBlocks.litGuardNames;cbn in member|-*;tauto.
Qed.
Lemma native:SourceNameFreeNative.Installed env1 names.
Proof.
  intros c member stored a b out result;apply expression.
  exact(old_native c member(TemporaryBasisFacts.native _ _ _ _ _ _ _ accepted c stored)a b out result).
Qed.
End Accepted.
End FormerNameFreeInputs.
Print Assumptions FormerNameFreeInputs.heads.
Print Assumptions FormerNameFreeInputs.native.
