(* SPDX-License-Identifier: Apache-2.0
   Copyright 2026 Fawad Haider.
   Adapted from FawadHa1der/lean4lean-to-rocq-hol, revision
   5aaf5789ca978a823f2bca76d8882281b61cdf79, rocq/LevelSat.v:443-496.
   Extract the assignment, characterize all separators and compose
   with the decision procedure on ConLeche levels. *)
From Stdlib Require Import List Bool Arith PeanoNat Lia.
From LeanPort Require Import SemanticModel LevelSat.
From Joint Require Import UniverseBridge EveryName.
Import ListNotations.
Unset Implicit Arguments.

Definition hits {n} (ls : list nat) (phi : CNF n) :=
  forall C, In C phi -> exists l, In l C /\ nth (rail l) ls 0 <> 0.

(** Exact description of all separating vectors, including partial
    assignments. On the relevant rails the small bound forces values in
    {0,1} and rules out activating both polarities of a variable. *)
Theorem separator_iff {n} (phi : CNF n) ls :
  vlevel_eval ls (small n) <> vlevel_eval ls (big phi) <->
  vlevel_eval ls (small n) <= 1 /\ hits ls phi.
Proof.
  assert (bound : forall g, In g (map (@clauseLvl n) phi) ->
                         vlevel_eval ls g <= vlevel_eval ls (small n)).
  { intros g hg. apply in_map_iff in hg as [C [<- _]].
    apply eval_clauseLvl_le. intros l _. apply le_eval_small. apply rail_lt. }
  unfold big, gates. cbn [vlevel_eval]. split.
  - intro h. split.
    + pose proof (@eval_foldl_imax_le _ ls _ two bound) as hmax.
      rewrite eval_two in hmax. lia.
    + intros C hc. apply eval_clauseLvl_ne_zero. intro hz.
      assert (hz' : exists g, In g (map (@clauseLvl n) phi) /\ vlevel_eval ls g = 0).
      { exists (clauseLvl C). split; [apply in_map; exact hc|exact hz]. }
      pose proof (@eval_foldl_imax_le_of_zero _ ls _ two bound hz'). lia.
  - intros [hs hit].
    assert (pos : forall g, In g (map (@clauseLvl n) phi) -> vlevel_eval ls g <> 0).
    { intros g hg. apply in_map_iff in hg as [C [<- hc]].
      apply eval_clauseLvl_ne_zero. now apply hit. }
    pose proof (@le_eval_foldl_imax _ ls two pos) as lo.
    rewrite eval_two in lo. lia.
Qed.

Definition complete_rails {n} (ls : list nat) (fallback : Fin n -> bool) (i : Fin n) :=
  if Nat.eqb (nth (yes (fin_val i)) ls 0) 0 then
    if Nat.eqb (nth (no (fin_val i)) ls 0) 0 then fallback i else false
  else true.

(** Every completion works, with arbitrary independent choices on variables
    for which neither rail is asserted. *)
Theorem decode_any {n} (phi : CNF n) ls :
  vlevel_eval ls (small n) <> vlevel_eval ls (big phi) ->
  forall (fallback : Fin n -> bool) C, In C phi -> ClauseSat (complete_rails ls fallback) C.
Proof.
  intro h. apply separator_iff in h as [hs hit]. intros fallback C hc.
  destruct (hit C hc) as [l [hl hn]]. exists l. split; [exact hl|].
  unfold complete_rails. destruct (snd l) eqn:hp.
  - rewrite (@rail_pos n l hp) in hn. apply Nat.eqb_neq in hn. now rewrite hn.
  - rewrite (@rail_neg n l hp) in hn.
    destruct (Nat.eqb (nth (yes (fin_val (fst l))) ls 0) 0) eqn:hy.
    + apply Nat.eqb_neq in hn. now rewrite hn.
    + apply Nat.eqb_neq in hy.
      pose proof (@two_le_eval_small n _ ls (fin_isLt (fst l)) hy hn). lia.
Qed.

Definition cnf_decision {n} (phi : CNF n) := decide (con (small n)) (con (big phi)).
Definition cnf_vector {n} (phi : CNF n) :=
  vector (witness (con (small n)) (con (big phi)))
    (Nat.max (width (small n)) (width (big phi))).
Definition solution {n} (phi : CNF n) : Fin n -> bool :=
  complete_rails (cnf_vector phi) (fun _ => false).

Theorem cnf_positive {n} (phi : CNF n) :
  cnf_decision phi = L.Accept true <-> ~ Sat phi.
Proof. unfold cnf_decision. rewrite decision_exact. apply cnf_semantics. Qed.

Theorem cnf_separator {n} (phi : CNF n) :
  cnf_decision phi = L.Accept false ->
  vlevel_eval (cnf_vector phi) (small n) <> vlevel_eval (cnf_vector phi) (big phi).
Proof.
  unfold cnf_vector, cnf_decision. rewrite !vector_eval by lia. apply decision_negative.
Qed.

Theorem cnf_solution {n} (phi : CNF n) :
  cnf_decision phi = L.Accept false ->
  forall C, In C phi -> ClauseSat (solution phi) C.
Proof.
  intro h. unfold solution. exact (decode_any phi _ (cnf_separator phi h) (fun _ => false)).
Qed.

Theorem cnf_negative {n} (phi : CNF n) :
  cnf_decision phi = L.Accept false <-> Sat phi.
Proof.
  split.
  - intro h. exists (solution phi). exact (cnf_solution phi h).
  - intro sat. destruct (decision_total (con (small n)) (con (big phi))) as [[|] h].
    + exfalso. exact (proj1 (cnf_positive phi) h sat).
    + exact h.
Qed.

Example contradiction_verdict : cnf_decision selfContradiction = L.Accept true.
Proof. apply cnf_positive. exact not_sat_selfContradiction. Qed.

Example forced_literal :
  cnf_decision singlePos = L.Accept false /\ solution singlePos fin0_1 = true.
Proof.
  pose proof (proj2 (cnf_negative singlePos) sat_singlePos) as h. split; [exact h|].
  destruct (cnf_solution singlePos h [(fin0_1, true)] (or_introl eq_refl))
    as [l [[hl|[]] val]]. subst l. exact val.
Qed.

Print Assumptions separator_iff.
Print Assumptions decode_any.
Print Assumptions cnf_positive.
Print Assumptions cnf_separator.
Print Assumptions cnf_solution.
Print Assumptions cnf_negative.
Print Assumptions contradiction_verdict.
Print Assumptions forced_literal.

(** For canonical dual rails there is a pointwise inverse, so distinct
    satisfying assignments cannot collapse to the same separating vector. *)
Theorem canonical_decodes {n} (a b : Fin n -> bool) i :
  complete_rails (railList n (ofFin a)) b i = a i.
Proof.
  unfold complete_rails.
  rewrite (@nth_railList_yes (ofFin a) n _ (fin_isLt i)),
    (@nth_railList_no (ofFin a) n _ (fin_isLt i)), ofFin_val.
  destruct (a i); reflexivity.
Qed.

Theorem canonical_separator_iff {n} (phi : CNF n) (a : Fin n -> bool) :
  let ls := railList n (ofFin a) in
  vlevel_eval ls (small n) <> vlevel_eval ls (big phi) <->
  forall C, In C phi -> ClauseSat a C.
Proof.
  cbv zeta. rewrite separator_iff. split.
  - intros [_ hit] C hc. destruct (hit C hc) as [l [hl hn]].
    exists l. split; [exact hl|]. rewrite nth_railList_rail, ofFin_val in hn.
    destruct (Bool.eqb (a (fst l)) (snd l)) eqn:eq.
    + now apply Bool.eqb_true_iff.
    + contradiction.
  - intro sat. split.
    + apply eval_small_le_one.
      * intros i hi. rewrite (@nth_railList_yes (ofFin a) n i hi),
          (@nth_railList_no (ofFin a) n i hi).
        destruct (ofFin a i); [right|left]; reflexivity.
      * intros j _. apply nth_railList_le.
    + intros C hc. destruct (sat C hc) as [l [hl hv]].
      exists l. split; [exact hl|].
      rewrite nth_railList_rail, ofFin_val, hv, Bool.eqb_reflx. discriminate.
Qed.

Print Assumptions canonical_decodes.
Print Assumptions canonical_separator_iff.
