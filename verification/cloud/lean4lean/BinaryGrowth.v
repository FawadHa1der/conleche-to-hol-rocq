(** Output size of the unmodified LeanPort normalizer on a family of
    trivial SAT instances. Atoms are counted with multiplicity. *)
From Stdlib Require Import List Arith PeanoNat Lia.
From LeanPort Require Import SemanticModel LevelSat UniverseSoundness.
From Joint Require Import UniverseBridge EveryName BinderProbe.
Import ListNotations.
Unset Implicit Arguments.

Definition either_rail : Clause 1 := [(fin0_1, true); (fin0_1, false)].
Fixpoint copies (m : nat) : CNF 1 :=
  match m with 0 => [] | S k => copies k ++ [either_rail] end.

Lemma copies_size m : cnfSize (copies m) = 3 * m.
Proof.
  assert (step : forall phi : CNF 1, cnfSize (phi ++ [either_rail]) = cnfSize phi + 3).
  { intro phi. induction phi as [|c phi ih]; [reflexivity|].
    unfold cnfSize in *. simpl in *. lia. }
  induction m; [reflexivity|]. cbn [copies]. rewrite step. lia.
Qed.

Lemma copies_step m :
  gates (copies (S m)) = VLIMax (gates (copies m)) (clauseLvl either_rail).
Proof. unfold gates. cbn [copies]. rewrite map_app, fold_left_app. reflexivity. Qed.

Local Lemma combine_length x y xs :
  LU.combine_levels x y = LP.Accept xs ->
  exists a b, x = LP.Accept a /\ y = LP.Accept b /\ length xs = length a + length b.
Proof.
  destruct x as [a| |], y as [b| |]; try discriminate. intro h.
  exists a, b. inversion h; subst. split; [reflexivity|]. split; [reflexivity|].
  apply length_app.
Qed.

Local Lemma rail_length fuel u p n xs :
  LU.normalize_aux fuel (LP.LIMax u (LP.LParam n)) p 0 = LP.Accept xs ->
  exists f a, LU.normalize_aux f u (LU.guard_insert n p) 0 = LP.Accept a /\
              length xs = S (length a).
Proof.
  destruct fuel as [|f]; [discriminate|]. cbn [LU.normalize_aux].
  destruct (LU.normalize_aux f u (LU.guard_insert n p) 0) as [a| |] eqn:ha;
    try discriminate.
  intro h. exists f, a. split; [exact ha|]. inversion h; reflexivity.
Qed.

Local Definition chain m := translate (con (gates (copies m))).

(** Each binary clause gives two branches, each with a fresh rail atom
    and the complete preceding output. The zero tail contributes no atom. *)
Local Lemma chain_length m fuel p xs :
  LU.normalize_aux fuel (chain m) p 0 = LP.Accept xs ->
  length xs + 2 = 3 * 2 ^ m.
Proof.
  revert fuel p xs. induction m as [|m ih]; intros fuel p xs h.
  - destruct fuel as [|[|[|f]]]; try discriminate.
    inversion h; reflexivity.
  - unfold chain in h. rewrite copies_step in h.
    change (LU.normalize_aux fuel
      (LP.LIMax (chain m)
        (LP.LMax (LP.LParam (encode (key 0)))
          (LP.LMax (LP.LParam (encode (key 1))) LP.LZero))) p 0 = LP.Accept xs) in h.
    destruct fuel as [|f]; [discriminate|].
    cbn [LU.normalize_aux] in h.
    apply combine_length in h as [a [b [ha [hb hlen]]]].
    apply rail_length in ha as [fl [l [hl hla]]].
    destruct f as [|f]; [discriminate|]. cbn [LU.normalize_aux] in hb.
    apply combine_length in hb as [c [d [hc [hd hlen']]]].
    apply rail_length in hc as [fr [r [hr hlc]]].
    destruct f; [discriminate|]. inversion hd; subst.
    pose proof (ih _ _ _ hl). pose proof (ih _ _ _ hr).
    cbn [Nat.pow length] in *. lia.
Qed.

Definition high m := translate (con (big (copies m))).

Local Lemma high_length m fuel xs :
  LU.normalize_level fuel (high m) = LP.Accept xs ->
  length xs = 3 * 2 ^ m + 2.
Proof.
  intro hx. unfold high, LU.normalize_level in hx. rewrite meta_free in hx.
  change (LU.normalize_aux fuel (LP.LMax (translate (con (small 1))) (chain m))
    [] 0 = LP.Accept xs) in hx.
  destruct fuel as [|fuel]; [discriminate|].
  cbn [LU.normalize_aux] in hx.
  apply combine_length in hx as [a [b [ha [hb hl]]]].
  pose proof (chain_length m fuel [] b hb).
  assert (length a = 4).
  { destruct fuel as [|[|[|[|[|[|[|f]]]]]]]; try discriminate.
    inversion ha; reflexivity. }
  lia.
Qed.

Theorem binary_growth m :
  let f := budget (con (small 1)) (con (big (copies m))) in
  S (S f) = 6 * m + 17 /\
  exists xs, LU.normalize_level f (high m) = LP.Accept xs /\
             length xs = 3 * 2 ^ m + 2.
Proof.
  cbv zeta. split.
  - pose proof (proj2 (cnf_binder_size (copies m))) as h. rewrite copies_size in h. lia.
  - destruct (normalize_level_sufficient_fuel _ (high m) (meta_free _)
       (Nat.le_max_r (level_nodes (translate (con (small 1)))) (level_nodes (high m))))
      as [xs hx]. exists xs. split; [exact hx|].
    exact (high_length m _ _ hx).
Qed.

Print Assumptions binary_growth.
