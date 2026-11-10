(** New block tables are invisible to earlier declaration prefixes because
    their structure names were absent there. Existing raw table absence,
    as well as presence, is preserved for every previously visible name. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockTail SourceEnvironmentPrefix SourceGeneralPrefix.
Import ListNotations.
Unset Implicit Arguments.
Module BlockTableGeometry.
Import BlockInstallation UniformBlockInstall.
Module B:=InductiveBlocks.
Module G:=SourceGeneralPrefix.
Lemma added:forall old env tbl,G.Extends old env->Env_find old(pt_structName tbl)=None->
  G.Extends old(mkEnv(env_consts env)(tbl::env_tables env)).
Proof.
  intros old env tbl hg fresh;constructor.
  - exact(G.suffix old env hg).
  - intros n ci hf;exact(G.retained old env hg n ci hf).
  - intros n ci hf;cbn[env_tables find_table];destruct(Name_eqb(pt_structName tbl)n)eqn:he.
    + apply Name_eqb_eq in he;subst n;rewrite fresh in hf;discriminate.
    + exact(G.tables old env hg n ci hf).
Qed.
Theorem table:forall old t c lps np nf sort guards cv env out,
  G.Extends old env->Env_find old t=None->
  checkStructProjTable t c lps np nf sort guards cv env=ret out->G.Extends old out.
Proof.
  intros old t c lps np nf sort guards cv env out hg fresh hr;unfold checkStructProjTable in hr.
  apply bind_ok in hr as[bodies[hb hr]];do 3(apply bind_ok in hr as[[][_ hr]]);inversion hr;subst out.
  apply added;assumption.
Qed.
Theorem tables:forall p entries old env out,G.Extends old env->
  (forall ms cs sorts,In(ms,(cs,sorts))entries->Env_find old(cv_name(B.ms_cvT ms))=None)->
  checkBlockTables p entries env=ret out->G.Extends old out.
Proof.
  intros p entries;induction entries as[|[ms[cs sorts]]rest ih];intros old env out hg fresh hr;[inversion hr;subst;exact hg|].
  cbn[checkBlockTables]in hr;apply bind_ok in hr as[next[ht hr]];eapply ih;[|intros m cs' sorts' hin;apply(fresh m cs' sorts');right;exact hin|exact hr].
  destruct cs as[|[cv nf][|c' restC]];try(inversion ht;subst;exact hg).
  destruct sorts as[|us[|us' restS]];try(inversion ht;subst;exact hg).
  destruct(Nat.eqb(B.ms_nIdx ms)0);[eapply table;[exact hg|apply(fresh ms [(cv,nf)][us]);left;reflexivity|exact ht]|inversion ht;subst;exact hg].
Qed.
Theorem unique:forall p entries env out,SourceEnvironmentPrefix.Unique env->checkBlockTables p entries env=ret out->SourceEnvironmentPrefix.Unique out.
Proof. intros;unfold SourceEnvironmentPrefix.Unique;rewrite(checkBlockTables_constants _ _ _ _ H0);exact H. Qed.
End BlockTableGeometry.
Print Assumptions BlockTableGeometry.tables.
