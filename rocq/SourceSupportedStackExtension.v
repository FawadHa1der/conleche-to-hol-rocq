(** Local reading and satisfaction equivalence at supported visit stacks.
    Constructor installation retains old tables, and the old table-name
    invariant prevents a newly added name from activating a latent table. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity OpenTyping
  SourceModelExtension SourceSupportedReflection SourceTablePresence BlockProjectionScopes
  SourceResolveSyntax SourceVariableBindings SourceStackBindings NestedStackSupport NestedVisitSupport
  NestedSubstitutionReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSupportedStackExtension.
Import BlockInstallation BlockPositivity OpenTyping.
Section Extension.
Context{V:Type}{ST:SetTheory V}.
Variables(env next:Env)(cval nextval:Name->(Name->nat)->V).
Hypothesis growth:SourceModelExtension.Holds env cval next nextval.
Hypothesis tables:env_tables next=env_tables env.
Hypothesis presence:SourceTablePresence.Holds env.
Theorem satisfaction:forall gamma phi rho,Sat cval env phi gamma rho->Sat nextval next phi gamma rho.
Proof.
  induction gamma as[|a gamma ih];intros phi rho accepted;[exact I|].
  destruct accepted as[tail[denoted[typed member]]].
  destruct(SourceModelExtension.denotation env cval next nextval growth a phi(shiftE 1 0 rho)denoted)as[equal ready].
  cbn[Sat];split;[apply ih;exact tail|split;[exact ready|rewrite equal;exact(conj typed member)]].
Qed.
Theorem table:forall n,Env_findTable next n=Env_findTable env n.
Proof.
  intro n;unfold Env_findTable;rewrite tables.
  destruct(find_table(env_tables env)n)as[tbl|]eqn:found.
  - destruct(presence tbl(BlockProjectionScopes.table_found _ _ _ found))as[ci visible].
    rewrite(SourceTablePresence.table_name _ _ _ found)in visible.
    rewrite visible,(SourceModelExtension.lookup _ _ _ _ growth n ci visible);reflexivity.
  - destruct(Env_find next n),(Env_find env n);reflexivity.
Qed.
Theorem projection:forall n i,Env_findProj next n i=Env_findProj env n i.
Proof. intros;unfold Env_findProj;rewrite table;reflexivity. Qed.
Lemma projection_back:forall n i entry,Env_findProj next n i=Some entry->Env_findProj env n i=Some entry.
Proof. intros n i entry found;rewrite <-projection;exact found. Qed.
Theorem context:forall gamma,NestedStackSupport.Args env gamma->forall phi rho,
  Sat nextval next phi gamma rho<->Sat cval env phi gamma rho.
Proof. intros;apply SourceSupportedReflection.context;[exact growth|exact projection_back|assumption]. Qed.
Theorem stack:forall ctx root prog,
  (forall n ci,ctxFind ctx n=Some ci->SourceResolveSyntax.R env(cv_type(toConstantVal ci)))->
  NestedStackSupport.Args env(map fvarTypeD root)->NestedStackSupport.Stack env prog->forall phi rho,
  Sat nextval next phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root prog))rho<->
  Sat cval env phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root prog))rho.
Proof.
  intros ctx root prog types roots supported phi rho;apply context,NestedStackSupport.context.
  exact(NestedStackSupport.annotations env ctx types root prog roots supported).
Qed.
Theorem values:forall d args,NestedStackSupport.Args env args->forall phi rho,
  NestedSubstitutionReading.readValues nextval next phi d rho args=
  NestedSubstitutionReading.readValues cval env phi d rho args.
Proof.
  intros d args supported phi rho;unfold NestedSubstitutionReading.readValues;apply map_ext_in.
  intros a inside;apply SourceSupportedReflection.reading;[exact growth|apply NestedStackSupport.close].
  exact(proj1(Forall_forall _ _)supported a inside).
Qed.
Theorem argument:forall d a,SourceResolveSyntax.R env a->forall phi rho,
  WellDenoted nextval next phi rho(readAt d a)->WellDenoted cval env phi rho(readAt d a).
Proof.
  intros d a supported phi rho ready;apply(SourceSupportedReflection.denoted env next cval nextval growth projection_back).
  - apply NestedStackSupport.close;exact supported.
  - exact ready.
Qed.
End Extension.
End SourceSupportedStackExtension.
Print Assumptions SourceSupportedStackExtension.stack.
Print Assumptions SourceSupportedStackExtension.values.
