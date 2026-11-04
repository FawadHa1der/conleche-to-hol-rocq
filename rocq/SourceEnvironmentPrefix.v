(** Finite environment geometry used to connect phase-A installation with
    phase-B visibility snapshots. Extensions retain the exact old suffix
    and table list; unique names make the fixed-index prefix lookup exact. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceIndexPrefix SourceCheckerSplit SourceBasisStage.
Import ListNotations.
Unset Implicit Arguments.
Module SourceEnvironmentPrefix.
Import BlockInstallation.
Definition Extends old next:=exists added,next=mkEnv(added++env_consts old)(env_tables old).
Definition Unique env:=NoDup(map ci_name(env_consts env)).
Lemma reflexive:forall env,Extends env env.
Proof. intros[cs ts];exists[];reflexivity. Qed.
Lemma cons:forall env ci,Extends env(mkEnv(ci::env_consts env)(env_tables env)).
Proof. intros;exists[ci];reflexivity. Qed.
Lemma transitive:forall a b c,Extends a b->Extends b c->Extends a c.
Proof.
  intros a b c[x ->][y ->];exists(y++x);cbn[env_consts env_tables];rewrite app_assoc;reflexivity.
Qed.
Theorem prefix:forall old final,Extends old final->SourceIndexPrefix.prefix final(length(env_consts old))=old.
Proof.
  intros[cs ts]final[added ->];unfold SourceIndexPrefix.prefix;cbn[env_consts env_tables].
  rewrite length_app;replace(length added+length cs-length cs)with(length added)by lia.
  rewrite skipn_app,skipn_all,Nat.sub_diag;reflexivity.
Qed.
Theorem indexed_lookup:forall old final,Extends old final->Unique final->forall n,
  SourceIndex.find(SourceIndex.restrictTo(SourceIndex.make final)(length(env_consts old)))n=Env_find old n.
Proof. intros;rewrite SourceIndexPrefix.find_prefix by exact H0;rewrite(prefix old final H);reflexivity. Qed.
Theorem indexed_table:forall old final,Extends old final->Unique final->forall n,
  SourceIndex.findTable(SourceIndex.restrictTo(SourceIndex.make final)(length(env_consts old)))n=Env_findTable old n.
Proof. intros;rewrite SourceIndexPrefix.table_prefix by exact H0;rewrite(prefix old final H);reflexivity. Qed.
Lemma absent:forall cs n,find_const cs n=None->~In n(map ci_name cs).
Proof.
  induction cs as[|ci cs ih];intros n h;[intro hin;contradiction|].
  cbn[find_const]in h;destruct(Name_eqb(ci_name ci)n)eqn:he;[discriminate|].
  intros[hn|hin];[apply Name_eqb_neq in he;contradiction|exact(ih n h hin)].
Qed.
Lemma unique_cons:forall env ci,Unique env->Env_find env(ci_name ci)=None->Unique(mkEnv(ci::env_consts env)(env_tables env)).
Proof. intros;constructor;[apply absent;exact H0|exact H]. Qed.
Lemma header_fresh:forall env cv,SourceCheckerSplit.installHeader env cv=ret tt->Env_find env(cv_name cv)=None.
Proof.
  intros env cv h;unfold SourceCheckerSplit.installHeader in h;apply bind_ok in h as[[][hg h]].
  apply guard_ok in hg as[hg _];destruct(Env_find env(cv_name cv));[discriminate|reflexivity].
Qed.
Theorem basis_one:forall env ci out,SourceBasisStage.installOne env ci=ret out->
  Extends env out/\(Unique env->Unique out).
Proof.
  intros env ci out h;unfold SourceBasisStage.installOne in h;apply bind_ok in h as[[][hg h]].
  inversion h;subst out;split;[apply cons|intro hu;apply unique_cons;[exact hu|]].
  apply guard_ok in hg as[hg _];destruct(Env_find env(ci_name ci));[discriminate|reflexivity].
Qed.
Theorem basis_many:forall ds env out,SourceBasisStage.installMany env ds=ret out->
  Extends env out/\(Unique env->Unique out).
Proof.
  induction ds as[|ci rest ih];intros env out hr.
  - inversion hr;subst out;split;[apply reflexive|auto].
  - cbn[SourceBasisStage.installMany]in hr;apply bind_ok in hr as[next[hc hr]].
    destruct(basis_one env ci next hc)as[he hu];destruct(ih next out hr)as[he' hu'];split;
      [eapply transitive;[exact he|exact he']|intro hn;apply hu',hu;exact hn].
Qed.
Theorem basis:forall env kind out,SourceBasisStage.check env kind=ret out->
  Extends env out/\(Unique env->Unique out).
Proof. intros;unfold SourceBasisStage.check in H;apply bind_ok in H as[[][hg h]];eapply basis_many;exact h. Qed.
End SourceEnvironmentPrefix.
Print Assumptions SourceEnvironmentPrefix.indexed_lookup.
Print Assumptions SourceEnvironmentPrefix.basis.
