(** Constant inference and definition unfolding with the source's preserving
    universe substitution. Agreement with legacy instL is used only after
    proving that every parameter is declared and the arity is exact. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel BlockInstall
  BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext
  SourceClaims SourceReduction CoreInference CoreReduction.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstants.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Lemma closed_scoped : forall e d, hasFvar e=false -> WScoped d e.
Proof.
  induction e; intros d h; cbn [hasFvar WScoped wscopedB] in *; try reflexivity; try discriminate.
  - apply orb_false_iff in h as [ha hb]; apply andb_true_iff; split; [exact (IHe1 d ha)|exact (IHe2 d hb)].
  - apply orb_false_iff in h as [ha hb]; apply andb_true_iff; split; [exact (IHe1 d ha)|exact (IHe2 d hb)].
  - apply orb_false_iff in h as [ha hb]; apply andb_true_iff; split; [exact (IHe1 d ha)|exact (IHe2 d hb)].
  - apply orb_false_iff in h as [hab hc]; apply orb_false_iff in hab as [ha hb].
    apply andb_true_iff; split; [apply andb_true_iff; split; [exact (IHe1 d ha)|exact (IHe2 d hb)]|exact (IHe3 d hc)].
  - exact (IHe d h).
Qed.
Lemma closed_leaves : forall e, hasFvar e=false -> fvarLeaves e=[].
Proof.
  induction e; intro h; cbn [hasFvar fvarLeaves] in *; try reflexivity; try discriminate.
  - apply orb_false_iff in h as [ha hb]; rewrite (IHe1 ha),(IHe2 hb); reflexivity.
  - apply orb_false_iff in h as [ha hb]; rewrite (IHe1 ha),(IHe2 hb); reflexivity.
  - apply orb_false_iff in h as [ha hb]; rewrite (IHe1 ha),(IHe2 hb); reflexivity.
  - apply orb_false_iff in h as [hab hc]; apply orb_false_iff in hab as [ha hb].
    rewrite (IHe1 ha),(IHe2 hb),(IHe3 hc); reflexivity.
  - exact (IHe h).
Qed.
Lemma instL_bound : forall e ps us, bvarBound (instL ps us e)=bvarBound e.
Proof. induction e; intros; cbn [instL bvarBound]; try reflexivity; congruence. Qed.
Lemma closed_frame : forall d e, hasFvar e=false -> bvarBound e=0 -> Frame d e.
Proof.
  intros d e hc hb; split; [apply closed_scoped; exact hc|split; [exact hb|]].
  intros l h; rewrite (closed_leaves e hc) in h; contradiction.
Qed.
Definition ClosedWithParams ps e := allLevelParamsDefined ps e=true /\ hasFvar e=false /\ bvarBound e=0.
Lemma inst_closed : forall ps us e, length us=length ps -> ClosedWithParams ps e ->
  hasFvar (instantiateLevels ps us e)=false /\ bvarBound (instantiateLevels ps us e)=0.
Proof.
  intros ps us e hl [hp [hc hb]]; rewrite instantiateLevels_defined by (assumption || symmetry; assumption).
  rewrite hasFvar_instL,instL_bound; auto.
Qed.
Section Constants.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Theorem infer : forall d c us ci,
  Env_find env c=Some ci -> length us=length (cv_lparams (toConstantVal ci)) ->
  ClosedWithParams (cv_lparams (toConstantVal ci)) (cv_type (toConstantVal ci)) ->
  SourceClaims.Full env m phi d (EConst c us)
    (instantiateLevels (cv_lparams (toConstantVal ci)) us (cv_type (toConstantVal ci))).
Proof.
  intros d c us ci hf hl hc he.
  destruct (inst_closed _ _ _ hl hc) as [hclosed hbound].
  split; [apply closed_frame; assumption|split].
  - intros l h; rewrite (closed_leaves _ hclosed) in h; contradiction.
  - intros gamma rho hctx hs hg.
    unfold readAt; rewrite !closeN_of_no_fvar by (assumption || reflexivity).
    pose proof (proj1 hc) as hp.
    rewrite instantiateLevels_defined by (assumption || symmetry; assumption).
    destruct (@em_type_ok V ST env m c ci hf phi rho us hl) as [hwT [hT hm]].
    split; [exists ci; auto|split; [split; assumption|exact hm]].
Qed.
Theorem infer_body : forall full r d c us ci,
  Env_find env c=Some ci -> length us=length (cv_lparams (toConstantVal ci)) ->
  ClosedWithParams (cv_lparams (toConstantVal ci)) (cv_type (toConstantVal ci)) ->
  CoreInference.body full r env d (EConst c us)=
    ret (instantiateLevels (cv_lparams (toConstantVal ci)) us (cv_type (toConstantVal ci))) /\
  SourceClaims.Full env m phi d (EConst c us)
    (instantiateLevels (cv_lparams (toConstantVal ci)) us (cv_type (toConstantVal ci))).
Proof.
  intros full r d c us ci hf hl hc; split.
  - cbn [CoreInference.body]; rewrite hf,hl,Nat.eqb_refl; reflexivity.
  - apply infer with (ci:=ci); assumption.
Qed.
Theorem delta : forall d c us ci value,
  Env_find env c=Some ci -> const_value ci=Some value ->
  length us=length (cv_lparams (toConstantVal ci)) ->
  ClosedWithParams (cv_lparams (toConstantVal ci)) value ->
  SourceClaims.Red env m phi d (EConst c us)
    (instantiateLevels (cv_lparams (toConstantVal ci)) us value).
Proof.
  intros d c us ci value hf hv hl hc he.
  destruct (inst_closed _ _ _ hl hc) as [hclosed hbound].
  split; [apply closed_frame; assumption|split].
  - intros l h; rewrite (closed_leaves _ hclosed) in h; contradiction.
  - intros gamma rho hctx hs hg hw hn.
    unfold readAt; rewrite !closeN_of_no_fvar by (assumption || reflexivity).
    pose proof (proj1 hc) as hp.
    rewrite instantiateLevels_defined by (assumption || symmetry; assumption).
    exact (@Red_delta_sound V ST env m phi gamma c us ci value hf hv hl rho hs hw hn).
Qed.
Theorem unfold_definition : forall d c us decl value hint,
  Env_find env c=Some (CIDefn decl value hint) -> length us=length (cv_lparams decl) ->
  ClosedWithParams (cv_lparams decl) value ->
  CoreReduction.unfoldDefinition env (EConst c us)=Some (instantiateLevels (cv_lparams decl) us value) /\
  SourceClaims.Red env m phi d (EConst c us) (instantiateLevels (cv_lparams decl) us value).
Proof.
  intros d c us decl value hint hf hl hc; split.
  - cbn [CoreReduction.unfoldDefinition getAppFn getAppArgs]; rewrite hf,hl,Nat.eqb_refl; reflexivity.
  - apply delta with (ci:=CIDefn decl value hint); [exact hf|reflexivity|exact hl|exact hc].
Qed.
End Constants.
End SourceConstants.
Print Assumptions SourceConstants.infer_body.
Print Assumptions SourceConstants.unfold_definition.
