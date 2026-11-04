(** Source syntax invariants after accepted temporary former installation.
    New former signatures have their actual checked scopes; recursor rules
    and projection tables are inherited unchanged from the old environment. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall FormerCheckFacts InductiveStageScopes
  SourceScopes SourceProjectionFrames CachedStoredFrames CachedIotaFrames BlockProjectionScopes FlatConstructorInstall.
Import ListNotations.
Unset Implicit Arguments.
Module TemporarySyntaxScopes.
Import BlockInstallation.
Lemma recursor_back:forall cvs p isRec start env name cv mi rp rules,
  Env_find(InductiveBlocks.consBlockInds p isRec cvs start env)name=Some(CIRec cv mi rp rules)->
  Env_find env name=Some(CIRec cv mi rp rules).
Proof.
  induction cvs as[|a cvs ih];intros p isRec start env name cv mi rp rules hr;[exact hr|].
  cbn[InductiveBlocks.consBlockInds]in hr;apply ih in hr.
  change((if Name_eqb(cv_name a)name then Some(CIInd a(InductiveBlocks.blockCapsAt p start isRec))else Env_find env name)=Some(CIRec cv mi rp rules))in hr.
  destruct(Name_eqb(cv_name a)name);[discriminate|exact hr].
Qed.
Lemma tables:forall cvs p isRec start env,
  env_tables(InductiveBlocks.consBlockInds p isRec cvs start env)=env_tables env.
Proof. induction cvs;intros;[reflexivity|cbn[InductiveBlocks.consBlockInds];rewrite IHcvs;reflexivity]. Qed.
Section Stage.
Variables(ops:CheckerOps)(env0 env1:Env)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal).
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Lemma output:env1=InductiveBlocks.consBlockInds p isRec cvs 0 env0.
Proof. destruct(FormerCheckFacts.checkBlockInds_runs _ _ _ _ _ _ _ accepted)as[a[b[c[d[e[h1[h2[h3[h4[h5[h6 he]]]]]]]]]]];exact he. Qed.
Theorem scopes:SourceScopes.Scoped env0->SourceScopes.Scoped env1.
Proof. intro hs;eapply InductiveStageScopes.formers;eassumption. Qed.
Theorem rules:CachedStoredFrames.RulesScope env0->CachedStoredFrames.RulesScope env1.
Proof. intros hs c cv mi rp rs hf;apply(hs c cv mi rp rs);rewrite output in hf;eapply recursor_back;exact hf. Qed.
Theorem rhs:CachedIotaFrames.RhsScope env0->CachedIotaFrames.RhsScope env1.
Proof. intros hs c cv mi rp rs hf;apply(hs c cv mi rp rs);rewrite output in hf;eapply recursor_back;exact hf. Qed.
Theorem table_scopes:BlockProjectionScopes.Scoped env0->BlockProjectionScopes.Scoped env1.
Proof. intro hs;apply(BlockProjectionScopes.same_tables env0 env1);[rewrite output,tables;reflexivity|exact hs]. Qed.
Theorem projections:BlockProjectionScopes.Scoped env0->SourceProjectionFrames.Scoped env1.
Proof.
  intros hs n i entry hf;destruct(BlockProjectionScopes.projection env1(table_scopes hs)n i entry hf)as[hfvar[hl hb]].
  split;[exact hfvar|exact(FlatConstructorInstallation.bvarBound_guard _ _ hb)].
Qed.
End Stage.
End TemporarySyntaxScopes.
Print Assumptions TemporarySyntaxScopes.scopes.
Print Assumptions TemporarySyntaxScopes.projections.
