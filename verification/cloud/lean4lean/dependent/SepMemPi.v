(** Formation for Kripke candidates. The domain and fibre predicates
    use the intersection [Val], a canonical choice even when a candidate
    is only known to exist propositionally. *)
From Joint Require Export SepCanonical EquationsComputable.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition shifted_val U G A D := Val U (D ++ G) (Shift D A).

Lemma shift_dec {U G A u} :
  SortedPiCancellation venv_empty -> wf U G -> has U G A (VSort u) ->
  Member U G (VSort u) A ->
  forall D, wf U (D ++ G) ->
    Dec U (D ++ G) (Shift D A) (height U u) (shifted_val U G A D).
Proof.
  intros pi wg ha m D w. pose proof (VIsDefEq_sort_r VEnvWF_empty wg ha) as wu.
  destruct (val_sort w wu (m D w)) as [R d].
  exact (dec_canonical pi w (strat_shift_type D ha) d).
Qed.

Lemma mem_pi {U G A B u v} :
  SortedPiCancellation venv_empty -> wf U G ->
  has U G A (VSort u) -> has U (A :: G) B (VSort v) ->
  Member U G (VSort u) A -> Member U (A :: G) (VSort v) B ->
  (forall D, wf U (D ++ G) -> forall x, has U (D ++ G) x (Shift D A) ->
    Member U (D ++ G) (Shift D A) x ->
    Member U (D ++ G) (VSort v) (vinst0 (under D B) x)) ->
  Member U G (VSort (VLIMax u v)) (VForallE A B).
Proof.
  intros pi wg ha hb ma mb fib D wd.
  pose proof (VIsDefEq_sort_r VEnvWF_empty wg ha) as wu.
  pose proof (VIsDefEq_sort_r VEnvWF_empty (strat_cons wg ha) hb) as wv.
  pose proof (strat_shift_type D ha) as a.
  pose proof (@VCtxLiftN_zero (length D) D G eq_refl) as liftD.
  assert (b : has U (Shift D A :: D ++ G) (under D B) (VSort v)).
  { exact (VIsDefEq_weakN (VEnvWF_closed VEnvWF_empty) hb (VCtxLiftN_succ A liftD)). }
  assert (fp : Fin U (D ++ G) (VForallE (Shift D A) (under D B))).
  { apply pi_fin.
    - exact (dec_fin (shift_dec pi wg ha ma wd)).
    - destruct (val_sort (strat_cons wg ha) wv (member_local (strat_cons wg ha) mb)) as [R d].
      destruct (dec_fin d) as [n f]. exists n.
      exact (norm_weak f (VCtxLiftN_succ A liftD)). }
  change (Val U (D ++ G) (VSort (VLIMax u v)) (VForallE (Shift D A) (under D B))).
  apply sort_val; [exact wd|exact (conj wu wv)|].
  change (exists R, Dec U (D ++ G) (VForallE (Shift D A) (under D B))
                    (vlevel_imax_nat (height U u) (height U v)) R).
  destruct (height U v) as [|j] eqn:J.
  - exists (Fin U (D ++ G)). eapply gd_prop; [apply VRTC_rfl|exact fp|].
    intro x; reflexivity.
  - pose (R := shifted_val U (D ++ G) (Shift D A)).
    pose (F := fun x => Val U (D ++ G) (vinst0 (under D B) x)).
    pose proof (shift_dec pi wd a (member_prefix (D:=D) ma)) as dom.
    exists (Arr U (D ++ G) (Shift D A) R F).
    eapply gd_pi with (R:=R) (F:=F).
    + apply VRTC_rfl.
    + exact fp.
    + exists u. split; [exact a|reflexivity].
    + exists v. split; assumption.
    + exact dom.
    + intros x tx kx. pose proof (karg_member pi wd a dom kx) as mx.
      pose proof (fib D wd x tx mx) as m.
      destruct (val_sort wd wv (member_local wd m)) as [T d].
      rewrite <- J.
      exact (dec_canonical (u:=v) pi wd
        (VIsDefEq_inst0 (VEnvWF_closed VEnvWF_empty) b tx) d).
    + intro f; reflexivity.
Qed.

Print Assumptions shift_dec.
Print Assumptions mem_pi.
