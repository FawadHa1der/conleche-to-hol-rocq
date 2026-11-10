(** A finite fresh declaration batch retains exact prefix geometry and
    uniqueness. Its source order is the actual successive-cons order. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceBasisStage SourceBasisPreservation SourceEnvironmentPrefix SourceGeneralPrefix.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFreshBatch.
Module BS:=SourceBasisStage.
Definition Fresh env cs:=NoDup(map ci_name cs)/\forall ci,In ci cs->Env_find env(ci_name ci)=None.
Theorem tail:forall env ci cs,Fresh env(ci::cs)->Fresh(BasisSyntax.BasisSyntax.addConstant ci env)cs.
Proof.
  intros env ci cs[hu hf];inversion hu as[|n ns hn ht];subst;split;[exact ht|].
  intros c hc;change((if Name_eqb(ci_name ci)(ci_name c)then Some ci else Env_find env(ci_name c))=None).
  destruct(Name_eqb(ci_name ci)(ci_name c))eqn:he.
  - apply Name_eqb_eq in he;exfalso;apply hn;rewrite he;apply in_map;exact hc.
  - apply hf;right;exact hc.
Qed.
Theorem sequential:forall cs env,Fresh env cs->BS.Fresh env cs.
Proof. induction cs;intros env hf;[exact I|];split;[apply(proj2 hf);left;reflexivity|apply IHcs;apply tail;exact hf]. Qed.
Theorem geometry:forall cs env,Fresh env cs->
  SourceGeneralPrefix.Extends env(BS.installed env cs)/\
  (SourceEnvironmentPrefix.Unique env->SourceEnvironmentPrefix.Unique(BS.installed env cs)).
Proof.
  induction cs;intros env hf;[split;[apply SourceGeneralPrefix.reflexive|auto]|].
  pose proof(proj2 hf a(or_introl eq_refl))as ha.
  destruct(IHcs _ (tail env a cs hf))as[he hu];split.
  - eapply SourceGeneralPrefix.transitive;[apply SourceGeneralPrefix.cons;exact ha|exact he].
  - intro hn;apply hu,SourceEnvironmentPrefix.unique_cons;assumption.
Qed.
Lemma prefix:forall xs ys env,Fresh env(xs++ys)->Fresh env xs.
Proof.
  intros xs ys env[hu hf];split;[rewrite map_app in hu;exact(NoDup_app_remove_r _ _ hu)|].
  intros ci hi;apply hf;apply in_or_app;left;exact hi.
Qed.
Theorem rest:forall xs ys env,Fresh env(xs++ys)->Fresh(BS.installed env xs)ys.
Proof. induction xs;intros ys env hf;[exact hf|cbn[BS.installed];apply IHxs;apply tail;exact hf]. Qed.
End SourceFreshBatch.
Print Assumptions SourceFreshBatch.geometry.
