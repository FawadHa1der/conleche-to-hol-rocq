(** Two unconditional fields of LeanPort.DefEqInjectivity in the empty
    environment, at all universe valuations and in open contexts. *)
From Joint Require Export SepSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Fields.
Variable ls : list nat.

Lemma env_inhabited U G :
  VCtxWF venv_empty U G -> exists s, Env ls G s s.
Proof.
  induction G as [|A G IH]; intros HG.
  - exists vsubst_id; exact I.
  - destruct HG as [HG [u H]]. destruct (IH HG) as [s E].
    pose proof (valid_type (sound_strong (ls:=ls) (VIsDefEq_strong VEnvWF_empty HG H)) E) as D.
    exists (vsubst_cons s (point (vsubst s A))).
    exact (env_cons E D (el_point D)).
Qed.

Lemma sort_el U G l A b :
  VHasTypeStrong venv_empty U G (VSort l) A b ->
  forall s, Env ls G s s ->
  exists k, Ext (El ls (vsubst s A)) (univ ls k).
Proof.
  intros H. remember (VSort l) as e eqn:E in H.
  induction H; try discriminate; intros s X.
  - exists (vlevel_eval ls (VLSucc l')). apply el_sort.
  - eapply IHVHasTypeStrong; eauto.
  - destruct (IHVHasTypeStrong3 E s X) as [k T].
    pose proof (valid_type (sound_strong H0) X) as Y.
    exists k. exact (ext_trans (ext_sym (el_eq Y)) T).
Qed.

Theorem sort_forcing U G l e :
  VCtxWF venv_empty U G ->
  VIsDefEqU venv_empty U G (VSort l) e ->
  forall s, Env ls G s s -> tag ls (VSort l) (vsubst s e).
Proof.
  intros HG [A H] s X.
  pose proof (VIsDefEq_strong VEnvWF_empty HG H) as T.
  destruct (sort_el (proj1 (VIsDefEqStrong_hasType' T)) X) as [k D].
  pose proof (proj1 (D _ _) (proj1 (sound_strong T X))) as K.
  apply univ_iff in K. destruct K as [R [_ [_ [_ W]]]]. exact W.
Qed.

End Fields.

Theorem empty_sort_inv {U G u v} :
  VCtxWF venv_empty U G ->
  VIsDefEqU venv_empty U G (VSort u) (VSort v) ->
  vlevel_equiv u v.
Proof.
  intros HG H ls. destruct (env_inhabited ls HG) as [s X].
  apply tag_sort_inv. exact (sort_forcing HG H X).
Qed.

Theorem empty_sort_forallE_inv {U G u A B} :
  VCtxWF venv_empty U G ->
  ~ VIsDefEqU venv_empty U G (VSort u) (VForallE A B).
Proof.
  intros HG H. destruct (env_inhabited [] HG) as [s X].
  exact (tag_no_confusion (sort_forcing HG H X)).
Qed.

Print Assumptions empty_sort_inv.
Print Assumptions empty_sort_forallE_inv.
