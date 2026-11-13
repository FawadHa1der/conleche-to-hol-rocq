(** Reflection is local to syntax whose names already resolve in the old
    environment, and to retained projection tables. It is therefore strong
    enough for recorded annotation contexts, without asserting arbitrary
    checker-service or new-syntax reflection. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall
  ResolvedReading SourceModelExtension.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSupportedReflection.
Import BlockInstallation.
Section Reflection.
Context{V:Type}{ST:SetTheory V}.
Variables(env next:Env)(cval nextval:Name->(Name->nat)->V).
Hypothesis growth:SourceModelExtension.Holds env cval next nextval.
Hypothesis projections:forall n i entry,Env_findProj next n i=Some entry->Env_findProj env n i=Some entry.
Lemma lookup:forall n,resolved env n=true->Env_find next n=Env_find env n.
Proof. intros n support;destruct(ResolvedReading.resolved_find env n support)as[ci found];rewrite found;exact(SourceModelExtension.lookup _ _ _ _ growth n ci found). Qed.
Lemma reading:forall e,constsResolve env e=true->forall phi rho,
  interp nextval next phi rho e=interp cval env phi rho e.
Proof. apply ResolvedReading.interp_resolved;[exact(SourceModelExtension.lookup _ _ _ _ growth)|exact(SourceModelExtension.values _ _ _ _ growth)]. Qed.
Lemma nat:resolved env natZeroName=true->resolved env natSuccName=true->natLit_wf next<->natLit_wf env.
Proof. intros h0 h1;unfold natLit_wf;rewrite(lookup _ h0),(lookup _ h1);reflexivity. Qed.
Lemma string:forallb(resolved env)InductiveBlocks.litGuardNames=true->strLit_wf next<->strLit_wf env.
Proof.
  intro guard;assert(each:forall n,In n InductiveBlocks.litGuardNames->resolved env n=true).
  { intros n inside;exact(proj1(forallb_forall _ _)guard n inside). }
  assert(h0:resolved env natZeroName=true)by(apply each;unfold InductiveBlocks.litGuardNames;simpl;tauto).
  assert(h1:resolved env natSuccName=true)by(apply each;unfold InductiveBlocks.litGuardNames;simpl;tauto).
  unfold strLit_wf;rewrite(nat h0 h1).
  rewrite(lookup listNilName),(lookup listConsName),(lookup charName),(lookup charOfNatName),(lookup stringOfListName)
    by(apply each;unfold InductiveBlocks.litGuardNames;simpl;tauto).
  reflexivity.
Qed.
Theorem denoted:forall e,constsResolve env e=true->forall phi rho,
  WellDenoted nextval next phi rho e->WellDenoted cval env phi rho e.
Proof.
  induction e as[i|i ty ih|u|n us|f ihf a iha|a iha b ihb|a iha b ihb|ty iht v ihv b ihb|[n|s]|n i e ih];
    intros support phi rho ready;cbn[constsResolve]in support;cbn[WellDenoted]in ready|-*;try exact ready.
  - rewrite(lookup n support)in ready;exact ready.
  - apply andb_true_iff in support as[sf sa];destruct ready as[hf[ha slots]].
    split;[apply ihf;assumption|split;[apply iha;assumption|]].
    rewrite(reading f sf phi rho),(reading a sa phi rho)in slots;exact slots.
  - apply andb_true_iff in support as[sa sb];destruct ready as[ha[ta[body[family[member typed]]]]].
    rewrite(reading a sa phi rho)in ta,body,member,typed;split;[apply iha;assumption|split;[exact ta|split]].
    + intros x hx;apply ihb;[exact sb|exact(body x hx)].
    + exists family;split;[intros x hx;rewrite <-(reading b sb phi(push x rho));apply member;exact hx|exact typed].
  - apply andb_true_iff in support as[sa sb];destruct ready as[ha[ta[body typed]]].
    rewrite(reading a sa phi rho)in ta,body,typed;split;[apply iha;assumption|split;[exact ta|split]].
    + intros x hx;apply ihb;[exact sb|exact(body x hx)].
    + intros x hx;rewrite <-(reading b sb phi(push x rho));apply typed;exact hx.
  - apply andb_true_iff in support as[stv sb];apply andb_true_iff in stv as[st sv].
    destruct ready as[hv hb];split;[apply ihv;assumption|].
    rewrite(reading v sv phi rho)in hb;apply ihb;assumption.
  - cbn[forallb]in support;repeat rewrite andb_true_iff in support.
    apply(proj1(nat ltac:(tauto)ltac:(tauto)));exact ready.
  - apply(proj1(string support));exact ready.
  - apply andb_true_iff in support as[sn se];destruct ready as[[entry found]sub];split.
    + exists entry;apply projections;exact found.
    + apply ih;assumption.
Qed.
Theorem context:forall gamma,Forall(fun e=>constsResolve env e=true)gamma->forall phi rho,
  Sat nextval next phi gamma rho<->Sat cval env phi gamma rho.
Proof.
  intros gamma supported;induction supported as[|a gamma sa rest ih];intros phi rho;[reflexivity|].
  cbn[Sat];rewrite ih,(reading a sa phi(shiftE 1 0 rho)).
  split;intros[sat[hden[type member]]];repeat split;try assumption.
  - exact(denoted a sa phi(shiftE 1 0 rho)hden).
  - exact(proj2(SourceModelExtension.denotation env cval next nextval growth a phi(shiftE 1 0 rho)hden)).
Qed.
End Reflection.
End SourceSupportedReflection.
Print Assumptions SourceSupportedReflection.context.
