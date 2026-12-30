(** Interpret Positive.model in the empty theory. B is interpreted by
    Prop, C by the identity on Prop and the polymorphic recursor by
    projection of its minor premise. The minor has codomain M (C p)
    whereas the recursor returns M p. The conversion below uses beta
    under the binder, so the motive may genuinely depend on p. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Singleton Interpret Pullback PullFields
  Injectivity EliminationWitness Unbounded Spectrum TwoBound.
From Reach Require Import Positive.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition ctor := VLam prop (VBVar 0).
Definition mot := VForallE prop (VSort (VLParam 0)).
Definition fib i := VApp (VBVar i) (VApp ctor (VBVar 0)).
Definition pre i := VForallE prop (fib i).
Definition elim := VLam mot (VLam (pre 1) (VBVar 0)).
Definition images n :=
  if name_eqb n F then elim else if name_eqb n maker then ctor else prop.

Lemma closed n : vclosed (images n).
Proof.
  unfold images. destruct (name_eqb n F), (name_eqb n maker);
    cbn; repeat split; lia.
Qed.

Lemma sort_prop U G : VHasType venv_empty U G prop (VSort (VLSucc VLZero)).
Proof. exact (VHasType_sort _ _ _ VLZero I). Qed.

Lemma ctor_type U G : VHasType venv_empty U G ctor (VForallE prop prop).
Proof. exact (VHasType_lam (sort_prop U G) (VDF_bvar (VLookupZero prop G))). Qed.

Lemma mot_type G : VHasType venv_empty 1 G mot
  (VSort (VLIMax (VLSucc VLZero) (VLSucc (VLParam 0)))).
Proof. exact (VHasType_forallE (sort_prop 1 G)
  (VHasType_sort _ _ _ (VLParam 0) (Nat.lt_0_succ 0))). Qed.

Lemma red G : VIsDefEq venv_empty 1 (prop :: G)
  (VApp ctor (VBVar 0)) (VBVar 0) prop.
Proof. exact (VDF_beta (VDF_bvar (VLookupZero prop (prop::G)))
  (VDF_bvar (VLookupZero prop G))). Qed.

Lemma convert G i : VLookup G i mot ->
  VIsDefEq venv_empty 1 G (pre (S i)) (VForallE prop (VApp (VBVar (S i)) (VBVar 0)))
    (VSort (VLIMax (VLSucc VLZero) (VLParam 0))).
Proof.
  intro h. assert (m : VHasType venv_empty 1 (prop::G) (VBVar (S i)) mot).
  { exact (VDF_bvar (VLookupSucc prop h)). }
  exact (VDF_forallEDF (sort_prop 1 G) (VDF_appDF m (red G))).
Qed.

Lemma pre_type G : VHasType venv_empty 1 (mot::G) (pre 1)
  (VSort (VLIMax (VLSucc VLZero) (VLParam 0))).
Proof. exact (VIsDefEq_refl_l (@convert (mot::G) 0 (VLookupZero mot G))). Qed.

Lemma elim_type : VHasType venv_empty 1 [] elim (interpret images (recTy (VLParam 0))).
Proof.
  refine (VHasType_lam (mot_type []) (VHasType_lam (pre_type []) _)).
  exact (VDF_defeqDF (@convert [pre 1;mot] 1 ltac:(vlk))
    (VDF_bvar (VLookupZero (pre 1) [mot]))).
Qed.

Definition g := [prop;pre 1;mot].

Lemma compute : VIsDefEq venv_empty 1 g
  (VApp (VApp (VApp elim (VBVar 2)) (VBVar 1)) (VApp ctor (VBVar 0)))
  (VApp (VBVar 1) (VBVar 0)) (fib 2).
Proof.
  assert (m : VHasType venv_empty 1 g (VBVar 2) mot)
    by (apply VDF_bvar; unfold g; vlk).
  assert (f : VHasType venv_empty 1 g (VBVar 1) (pre 3))
    by (apply VDF_bvar; unfold g; vlk).
  assert (first : VIsDefEq venv_empty 1 g (VApp elim (VBVar 2))
    (VLam (pre 3) (VBVar 0)) (VForallE (pre 3) (pre 4))).
  { exact (VDF_beta (VHasType_lam (pre_type g)
      (VDF_bvar (VLookupZero (pre 1) (mot::g)))) m). }
  assert (second : VIsDefEq venv_empty 1 g (VApp (VApp elim (VBVar 2)) (VBVar 1))
    (VBVar 1) (pre 3)).
  { exact (VDF_trans (VDF_appDF first f) (VDF_beta (VDF_bvar (VLookupZero (pre 3) g)) f)). }
  exact (VDF_appDF (VDF_defeqDF (@convert g 2 ltac:(unfold g; vlk)) second)
    (red [pre 1;mot])).
Qed.

Lemma rules : realizes_rules model venv_empty images.
Proof.
  intros df [->|[]].
  exact (VDF_lamDF (mot_type []) (VDF_lamDF (pre_type [])
    (VDF_lamDF (sort_prop 1 [pre 1;mot]) compute))).
Qed.

Lemma signatures : realizes model venv_empty images.
Proof.
  intros c ci k.
  change ((if name_eqb c F then Some (Build_VConstant 1 (recTy (VLParam 0)))
    else if name_eqb c maker then Some cSig
    else if name_eqb c owner then Some bSig else None) = Some ci) in k.
  destruct (name_eqb c F) eqn:f.
  - apply name_eqb_eq in f. subst c. injection k as <-. exact elim_type.
  - destruct (name_eqb c maker) eqn:m.
    + apply name_eqb_eq in m. subst c. injection k as <-. exact (ctor_type 0 []).
    + destruct (name_eqb c owner) eqn:b; [|discriminate].
      apply name_eqb_eq in b. subst c. injection k as <-. exact (sort_prop 0 []).
Qed.

Theorem translate U G x y T : VIsDefEq model U G x y T ->
  VIsDefEq venv_empty U (map (interpret images) G)
    (interpret images x) (interpret images y) (interpret images T).
Proof.
  exact (@interpret_judgment images closed model venv_empty VEnvWF_empty signatures rules U G x y T).
Qed.

Lemma contexts U G : VCtxWF model U G ->
  VCtxWF venv_empty U (map (interpret images) G).
Proof.
  induction G as [|a G ih]; [exact (fun w => w)|]. intros [wg [u ty]].
  split; [exact (ih wg)|exists u; exact (translate ty)].
Qed.

Theorem pull : Pull model venv_empty.
Proof.
  intros U G x y T wg h. exists (fun _ => interpret images), [].
  rewrite cm_ctx_map, app_nil_r. split.
  - constructor; intros; try reflexivity.
    + apply interpret_liftN. exact closed.
    + apply interpret_inst. exact closed.
  - exact (conj (contexts wg) (translate h)).
Qed.

Theorem fields : SortFields model.
Proof. exact (pull_sort_fields pull empty_sort_fields). Qed.

Theorem no_one : ~ at_number model 1.
Proof.
  intros [T eq]. apply (@witness_forbidden venv_empty 0 VEnvWF_empty empty_injectivity).
  apply (positive_witness VEnvWF_empty). exists (interpret images T). exact (translate eq).
Qed.

Theorem proper : ~ collapsed model.
Proof.
  intro bad. exact (no_one (two_high (VEnvDeclsWF_to_VEnvWF history) bad 1)).
Qed.

Theorem spectrum U u : vlevel_wf U u ->
  (equal_selectors model U u <-> ceiling u = Some 0).
Proof.
  intro wu. pose proof (VEnvDeclsWF_to_VEnvWF history) as wf.
  rewrite (selector_spectrum wf wu). destruct (ceiling u) as [[|k]|].
  - split; [reflexivity|intro; exact (at_zero wf)].
  - split; [intro h; exfalso; exact (no_one (@downward model (S k) 1 wf ltac:(lia) h))|discriminate].
  - split; [intro h; contradiction (proper h)|discriminate].
Qed.

From Joint Require Import WeakHead StratChain StrengthClosed.

(** Reflection for the original language requires no restriction on
    intermediate derivations, even on the type of an untyped equality. *)
Lemma extends : venv_ordered venv_empty model.
Proof. split; [intros; discriminate|intros d k; contradiction]. Qed.

Theorem conservative U G x y T :
  Forall constant_free G -> constant_free x -> constant_free y -> constant_free T ->
  (VIsDefEq model U G x y T <-> VIsDefEq venv_empty U G x y T).
Proof.
  intros hg hx hy ht. split; [|apply (VEnvOrdered_preserve_VIsDefEq extends)].
  intro h. pose proof (translate h) as r.
  rewrite (interpret_ctx_free _ hg), (interpret_free _ hx), (interpret_free _ hy),
    (interpret_free _ ht) in r. exact r.
Qed.

Theorem conservative_untyped U G x y :
  Forall constant_free G -> constant_free x -> constant_free y ->
  (VIsDefEqU model U G x y <-> VIsDefEqU venv_empty U G x y).
Proof.
  intros hg hx hy. split; [|intros [T eq]; exists T; exact (VEnvOrdered_preserve_VIsDefEq extends eq)].
  intros [T eq]. pose proof (translate eq) as r.
  rewrite (interpret_ctx_free _ hg), (interpret_free _ hx), (interpret_free _ hy) in r.
  exists (interpret images T). exact r.
Qed.

Theorem remaining : DefEqInjectivity model <->
  SortedPiCancellation model /\ constant_bottom_faithful model.
Proof.
  rewrite (injectivity_iff_constant (VEnvDeclsWF_to_VEnvWF history)).
  split; [tauto|]. intros [pi bot]. split.
  - intros U G a b wg [u eq]. exact (@sf_sort model fields U G a b wg (ex_intro _ _ eq)).
  - split; [exact pi|]. split; [|exact bot].
    intros U G u A B wg [v eq]. exact (@sf_pi model fields U G u A B wg (ex_intro _ _ eq)).
Qed.

Print Assumptions closed.
Print Assumptions sort_prop.
Print Assumptions ctor_type.
Print Assumptions mot_type.
Print Assumptions red.
Print Assumptions convert.
Print Assumptions pre_type.
Print Assumptions elim_type.
Print Assumptions compute.
Print Assumptions rules.
Print Assumptions signatures.
Print Assumptions translate.
Print Assumptions contexts.
Print Assumptions pull.
Print Assumptions fields.
Print Assumptions no_one.
Print Assumptions proper.
Print Assumptions spectrum.
Print Assumptions extends.
Print Assumptions conservative.
Print Assumptions conservative_untyped.
Print Assumptions remaining.
