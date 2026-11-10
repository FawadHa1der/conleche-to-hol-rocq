(** Direct semantic reading of the source's preserving universe
    substitution. Missing parameters keep their original valuation,
    exactly as instantiateLevels does; no default-zero substitution is
    substituted for the source operation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics LevelCompare BlockInstall.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourcePreservingLevels.
Lemma constant_levels:forall ps vs phi ks us n,
  Level_substFn phi ps(map(UniverseCompare.subst ks us)vs)n=
  Level_substFn(UniverseCompare.substFn phi ks us)ps vs n.
Proof.
  induction ps;intros vs phi ks us n;destruct vs;unfold Level_substFn;cbn[map Level_subst_go];try reflexivity.
  destruct(Name_eqb a n);[apply UniverseCompare.eval_subst|apply IHps].
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env).
Hypothesis congruent:forall c phi psi,(forall n,phi n=psi n)->cval c phi=cval c psi.
Theorem value:forall phi ks us e rho,
  interp cval env phi rho(instantiateLevels ks us e)=
  interp cval env(UniverseCompare.substFn phi ks us)rho e.
Proof.
  intros phi ks us e.
  induction e as[i|idx ty ihty|u|c vs|f ihf a iha|A ihA b ihb|A ihA B ihB|T ihT v ihv b ihb|[n|s]|T i sub ihsub];
    intro rho;cbn[instantiateLevels interp];try reflexivity.
  - rewrite UniverseCompare.eval_subst;reflexivity.
  - destruct(Env_find env c)as[ci|];[|reflexivity];apply congruent;apply constant_levels.
  - rewrite ihf,iha;reflexivity.
  - rewrite ihA;apply lamV_congr;intros x hx;apply ihb.
  - rewrite ihA;apply piV_congr;intros x hx;apply ihB.
  - rewrite ihv,ihb;reflexivity.
  - apply interp_natLit_phi_congr.
  - apply interp_strLit_phi_congr;exact congruent.
  - rewrite ihsub;reflexivity.
Qed.
Theorem denotation:forall phi ks us e rho,
  WellDenoted cval env phi rho(instantiateLevels ks us e)<->
  WellDenoted cval env(UniverseCompare.substFn phi ks us)rho e.
Proof.
  intros phi ks us e.
  induction e as[i|idx ty ihty|u|c vs|f ihf a iha|A ihA b ihb|A ihA B ihB|T ihT v ihv b ihb|[n|s]|T i sub ihsub];
    intro rho;cbn[instantiateLevels WellDenoted];try tauto.
  - rewrite length_map;reflexivity.
  - rewrite(ihf rho),(iha rho),!value;reflexivity.
  - rewrite(ihA rho),!value.
    split;intros[h1[h2[h3[B[h4 h5]]]]];split;[exact h1|split;[exact h2|split]|exact h1|split;[exact h2|split]].
    + intros x hx;apply(ihb(push x rho));exact(h3 x hx).
    + exists B;split;[|exact h5];intros x hx;rewrite <-(value phi ks us b(push x rho));exact(h4 x hx).
    + intros x hx;apply(ihb(push x rho));exact(h3 x hx).
    + exists B;split;[|exact h5];intros x hx;rewrite(value phi ks us b(push x rho));exact(h4 x hx).
  - rewrite(ihA rho),!value.
    split;intros[h1[h2[h3 h4]]];split;[exact h1|split;[exact h2|split]|exact h1|split;[exact h2|split]].
    + intros x hx;apply(ihB(push x rho));exact(h3 x hx).
    + intros x hx;rewrite <-(value phi ks us B(push x rho));exact(h4 x hx).
    + intros x hx;apply(ihB(push x rho));exact(h3 x hx).
    + intros x hx;rewrite(value phi ks us B(push x rho));exact(h4 x hx).
  - rewrite(ihv rho),value,(ihb _);reflexivity.
  - rewrite(ihsub rho);reflexivity.
Qed.
End Reading.
End SourcePreservingLevels.
Print Assumptions SourcePreservingLevels.denotation.
