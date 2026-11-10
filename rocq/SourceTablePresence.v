(** Stored tables always name a visible former. This excludes latent tables
    becoming visible after an unrelated fresh constant is installed. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax Semantics EnvExtend BlockInstall BlockTail BlockProjectionScopes SourceTableModel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTablePresence.
Import BlockInstallation UniformBlockInstall.
Definition Holds env:=forall tbl,In tbl(env_tables env)->exists ci,Env_find env(pt_structName tbl)=Some ci.
Lemma empty:Holds Env_empty.
Proof. intros tbl h;contradiction. Qed.
Lemma none:forall env,env_tables env=[]->Holds env.
Proof. intros env ht tbl hi;rewrite ht in hi;contradiction. Qed.
Lemma table_name:forall tables n tbl,find_table tables n=Some tbl->pt_structName tbl=n.
Proof.
  induction tables as[|t ts ih];intros n tbl hf;[discriminate|].
  cbn[find_table]in hf;destruct(Name_eqb(pt_structName t)n)eqn:he;[inversion hf;subst tbl;apply Name_eqb_eq;exact he|eapply ih;exact hf].
Qed.
Lemma cons:forall env ci,Holds env->Env_find env(ci_name ci)=None->Holds(mkEnv(ci::env_consts env)(env_tables env)).
Proof.
  intros env ci hs fresh tbl hi;destruct(hs tbl hi)as[old hf];exists old;exact(proj2(Env_find_prepend_other fresh hf)).
Qed.
Theorem table_cons:forall env ci,Holds env->Env_find env(ci_name ci)=None->forall n,
  Env_findTable(mkEnv(ci::env_consts env)(env_tables env))n=Env_findTable env n.
Proof.
  intros env ci hs fresh n;unfold Env_findTable;cbn[env_tables].
  destruct(find_table(env_tables env)n)as[tbl|]eqn:ht.
  - destruct(hs tbl(BlockProjectionScopes.table_found _ _ _ ht))as[old hf].
    rewrite(table_name _ _ _ ht)in hf;rewrite hf,(proj2(Env_find_prepend_other fresh hf));reflexivity.
  - destruct(Env_find(mkEnv(ci::env_consts env)(env_tables env))n),(Env_find env n);reflexivity.
Qed.
Theorem projections_cons:forall env ci,Holds env->Env_find env(ci_name ci)=None->forall n i,
  Env_findProj(mkEnv(ci::env_consts env)(env_tables env))n i=Env_findProj env n i.
Proof. intros;unfold Env_findProj;rewrite table_cons by assumption;reflexivity. Qed.
Theorem checked:forall t c lps np nf sort guards cv env out,Holds env->
  checkStructProjTable t c lps np nf sort guards cv env=ret out->Holds out.
Proof.
  intros t c lps np nf sort guards cv env out hs hr;unfold checkStructProjTable in hr.
  apply bind_ok in hr as[bodies[hb hr]];apply bind_ok in hr as[[][hscope hr]];apply bind_ok in hr as[[][hhead hr]];
    apply bind_ok in hr as[[][hfresh hr]];inversion hr;subst out.
  apply guard_ok in hhead as[hh _];destruct(Env_find env t)as[head|]eqn:he;[|discriminate].
  intros tbl[ht|ht];[subst tbl;exists head;exact he|exact(hs tbl ht)].
Qed.
End SourceTablePresence.
Print Assumptions SourceTablePresence.projections_cons.
Print Assumptions SourceTablePresence.checked.
