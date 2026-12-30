(** The type of a recursor waiting for its major argument remembers the
    entire motive. Comparison at a common type therefore fixes the level
    and motive before using any equality of the two waiting recursors. *)
From Cancel Require Export Fresh.
From Reach Require Retract Focus.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition r u m f := VApp (VApp (VConst F [u]) m) f.

Lemma inputs U G u m f T : VCtxWF model U G ->
  VHasType model U G (r u m f) T ->
  vlevel_wf U u /\ VHasType model U G m (motive u) /\
    VHasType model U G f (vinst0 minor m).
Proof.
  intros wg tx.
  destruct (VHasType_app_inv Retract.wf wg tx) as (A&D&tm&tf).
  destruct (VHasType_app_inv Retract.wf wg tm) as (X&Y&tF&arg).
  destruct (VHasType_const_inv Retract.wf wg tF) as (ci&_&wf&_).
  inversion wf as [|z rest wu _]; subst.
  pose proof (recursor_type G wu) as rec.
  pose proof (argument wg tF arg rec) as motive_ok.
  exact (conj wu (conj motive_ok (argument wg tm tf (VHasType_app rec motive_ok)))).
Qed.

Lemma canonical U G u m f : vlevel_wf U u ->
  VHasType model U G m (motive u) -> VHasType model U G f (vinst0 minor m) ->
  VHasType model U G (r u m f) (VForallE B (eta_tail m)).
Proof.
  intros wu tm tf.
  pose proof (VHasType_app (VHasType_app (recursor_type G wu) tm) tf) as h.
  change (VHasType model U G (r u m f)
    (VForallE B (VApp (vinst (vliftN 2 0 m) f 1) (VBVar 0)))) in h.
  rewrite (@vinst_vliftN_gen m f 1 0 1) in h by lia. exact h.
Qed.

Lemma recover_motive U G u v m n : VCtxWF model U G ->
  vlevel_wf U u -> vlevel_wf U v ->
  VHasType model U G m (motive u) -> VHasType model U G n (motive v) ->
  SortedEq model U (B::G) (eta_tail m) (eta_tail n) ->
  vlevel_equiv u v /\ VIsDefEq model U G m n (motive u).
Proof.
  intros wg wu wv tm tn [s h].
  pose proof (tb Focus.known G (U:=U)) as ty.
  pose proof (strat_cons wg ty) as wb.
  pose proof (Rank.align wb (eta_typed tm) h) as eq.
  pose proof (Rank.unique wb (VIsDefEq_refl_r eq) (eta_typed tn)) as same.
  pose proof (VDF_forallEDF ty (@VDF_sortDF model U (B::G) u v wu wv same)) as dom.
  exact (conj same (reflect_fresh wg tm (VDF_defeqDF (VDF_symm dom) tn) eq)).
Qed.

Lemma minor_congr U G u m n : VIsDefEq model U G m n (motive u) ->
  VIsDefEq model U G (vinst0 minor m) (vinst0 minor n)
    (VSort (VLIMax (VLSucc VLZero) u)).
Proof.
  intro mn.
  pose proof (VHasType_app (tc Focus.known (prop::G))
    (@VDF_bvar model U _ _ _ (VLookupZero prop G))) as tag.
  exact (VDF_forallEDF (VHasType_sort model U G VLZero I)
    (VDF_appDF (VIsDefEq_weak prop (VEnvWF_closed Retract.wf) mn) tag)).
Qed.

Theorem motives U G u v m n f g T :
  VCtxWF model U G -> VHasType model U G (r u m f) T ->
  VHasType model U G (r v n g) T ->
  vlevel_wf U u /\ vlevel_wf U v /\ vlevel_equiv u v /\
  VHasType model U G m (motive u) /\ VHasType model U G n (motive v) /\
  VIsDefEq model U G m n (motive u) /\
  VHasType model U G f (vinst0 minor m) /\ VHasType model U G g (vinst0 minor m).
Proof.
  intros wg l h. destruct (inputs wg l) as (wu&tm&tf).
  destruct (inputs wg h) as (wv&tn&tg).
  pose proof (Rank.compose wg (align_type wg (canonical wu tm tf) l)
    (align_type wg h (canonical wv tn tg))) as eq.
  destruct (recover_motive wg wu wv tm tn (proj2 (sorted_pi wg eq))) as [same mn].
  exact (conj wu (conj wv (conj same (conj tm (conj tn (conj mn
    (conj tf (VDF_defeqDF (VDF_symm (minor_congr mn)) tg)))))))).
Qed.

Theorem rebuild_rec U G u v m n f g T :
  VCtxWF model U G -> VHasType model U G (r u m f) T ->
  VHasType model U G (r v n g) T ->
  VIsDefEq model U G f g (vinst0 minor m) ->
  VIsDefEq model U G (r u m f) (r v n g) T.
Proof.
  intros wg l h fg. destruct (motives wg l h) as (wu&wv&same&_&_&mn&_).
  assert (rec : VIsDefEq model U G (VConst F [u]) (VConst F [v]) (recTy u)).
  { exact (@VDF_constDF model U G F (Build_VConstant 1 (recTy (VLParam 0)))
      [u] [v] eq_refl (Forall_cons u wu (Forall_nil _)) (Forall_cons v wv (Forall_nil _))
      eq_refl (Forall2_cons u v same (Forall2_nil _))). }
  exact (align_eq wg l (ex_intro _ _ (VDF_appDF (VDF_appDF rec mn) fg))).
Qed.

Print Assumptions inputs.
Print Assumptions canonical.
Print Assumptions recover_motive.
Print Assumptions minor_congr.
Print Assumptions motives.
Print Assumptions rebuild_rec.
