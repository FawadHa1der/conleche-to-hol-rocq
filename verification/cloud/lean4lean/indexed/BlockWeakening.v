(** Reuse an already verified declarative block above an arbitrary larger
    prefix. Freshness is necessary and sufficient, and follows from success
    of the actual update operation. This lemma concerns VInductDeclWF,
    not the executable recursor generator. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas EnvDeclTheory.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition fresh_block F d :=
  forall cv, In cv (ind_all_consts d) -> venv_constants F (vcv_name cv) = None.

Lemma earlier_absent E F n : venv_ordered E F ->
  venv_constants F n = None -> venv_constants E n = None.
Proof.
  intros ord e. destruct (venv_constants E n) eqn:k; [|reflexivity].
  pose proof (venv_ord_const ord k). congruence.
Qed.

Lemma inserted_absent F cs Q :
  venv_add_const_vals F cs = Some Q ->
  forall cv, In cv cs -> venv_constants F (vcv_name cv) = None.
Proof.
  revert F. induction cs as [|c cs ih]; intros F add cv mem; [contradiction|].
  cbn in add. destruct (venv_add_const F (vcv_name c) (vcv_const c)) as [G|] eqn:a;
    [|discriminate]. destruct mem as [<-|mem].
  - unfold venv_add_const in a. destruct (venv_constants F (vcv_name c)); congruence.
  - exact (earlier_absent (venv_add_const_ordered _ _ _ a) (ih _ add _ mem)).
Qed.

Lemma added_fresh F d Q : venv_add_induct F d = Some Q -> fresh_block F d.
Proof.
  unfold venv_add_induct.
  destruct (venv_add_const_vals F (ind_type_consts d)) as [M|] eqn:a; [|discriminate].
  destruct (venv_add_const_vals M (ind_ctor_consts d)) as [N|] eqn:b; [|discriminate].
  destruct (venv_add_const_vals N (vid_recs d)) as [P|] eqn:c; [|discriminate].
  intros _ cv mem. unfold ind_all_consts in mem. rewrite !in_app_iff in mem.
  destruct mem as [m|[m|m]].
  - exact (inserted_absent a m).
  - exact (earlier_absent (venv_add_const_vals_ordered a) (inserted_absent b m)).
  - exact (earlier_absent (venv_add_const_vals_ordered a)
      (earlier_absent (venv_add_const_vals_ordered b) (inserted_absent c m))).
Qed.

(** Insert the same telescope of constants into the smaller environment
    and maintain the order after every individual update. *)
Lemma restrict_insert cs E F Q :
  venv_ordered E F -> venv_add_const_vals F cs = Some Q ->
  exists P, venv_add_const_vals E cs = Some P /\ venv_ordered P Q.
Proof.
  revert E F. induction cs as [|c cs ih]; intros E F ord add.
  - cbn in add. injection add as <-. now exists E.
  - cbn in add |- *. unfold venv_add_const in add |- *.
    destruct (venv_constants F (vcv_name c)) eqn:a; [discriminate|].
    rewrite (earlier_absent ord a). eapply ih; [|exact add].
    split.
    + intros m ci. cbn. destruct (name_eqb m (vcv_name c)); [auto|apply (venv_ord_const ord)].
    + intro df. exact (venv_ord_defeq ord).
Qed.

Theorem block_weakening E F d : venv_ordered E F -> VInductDeclWF E d ->
  (fresh_block F d <-> VInductDeclWF F d).
Proof.
  intros ord wf. split; [intro fresh|exact (fun ok => vid_wf_fresh ok)].
  constructor.
  - exact fresh.
  - exact (vid_wf_nodup wf).
  - exact (vid_wf_uvars wf).
  - intros cv mem. exact (VConstantWF_mono ord (vid_wf_types wf mem)).
  - intros M a cv mem. destruct (restrict_insert ord a) as [X [x m]].
    exact (VConstantWF_mono m (vid_wf_ctors wf x mem)).
  - intros M N a b cv mem. destruct (restrict_insert ord a) as [X [x m]].
    destruct (restrict_insert m b) as [Y [y n]].
    exact (VConstantWF_mono n (vid_wf_recs wf x y mem)).
  - intros M N P a b c df mem. destruct (restrict_insert ord a) as [X [x m]].
    destruct (restrict_insert m b) as [Y [y n]].
    destruct (restrict_insert n c) as [Z [z p]].
    exact (VDefEqWF_mono p (vid_wf_iotas wf x y z mem)).
Qed.

Theorem independent_block F d Q :
  VInductDeclWF venv_empty d -> venv_add_induct F d = Some Q ->
  VInductDeclWF F d.
Proof.
  intros wf add.
  assert (ord : venv_ordered venv_empty F) by (split; cbn; intros; [discriminate|contradiction]).
  exact (proj1 (block_weakening ord wf) (added_fresh add)).
Qed.

Print Assumptions earlier_absent.
Print Assumptions inserted_absent.
Print Assumptions added_fresh.
Print Assumptions restrict_insert.
Print Assumptions block_weakening.
Print Assumptions independent_block.
