(** A joint check of the original LeanPort and ConLeche universes.
    This module is outside both primary builds. No checker calls the other. *)
From Stdlib Require Import List Arith PeanoNat NArith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping LevelSat.
From LeanPort Require Universes UniverseSoundness Syntax.
From ConLeche Require Import Syntax LevelCompare.
Import ListNotations UniverseCompare.
Module L := LeanPort.Syntax.

Definition key (i : nat) := NNum NAnon i.
Definition lkey (i : nat) := L.NameNum L.NameAnon (N.of_nat i).

Fixpoint con (u : VLevel) : Level :=
  match u with
  | VLZero => LZero
  | VLSucc a => LSucc (con a)
  | VLMax a b => LMax (con a) (con b)
  | VLIMax a b => LIMax (con a) (con b)
  | VLParam i => LParam (key i)
  end.

Fixpoint lean (u : VLevel) : L.level :=
  match u with
  | VLZero => L.LZero
  | VLSucc a => L.LSucc (lean a)
  | VLMax a b => L.LMax (lean a) (lean b)
  | VLIMax a b => L.LIMax (lean a) (lean b)
  | VLParam i => L.LParam (lkey i)
  end.

Definition env (xs : list nat) (n : Name) :=
  match n with NNum NAnon i => nth i xs 0 | _ => 0 end.
Definition lenv (xs : list nat) (n : L.name) :=
  match n with L.NameNum L.NameAnon i => nth (N.to_nat i) xs 0 | _ => 0 end.

Lemma con_eval xs u :
  Level_eval (env xs) (con u) = vlevel_eval xs u.
Proof.
  induction u; cbn [con Level_eval vlevel_eval]; try reflexivity.
  - now rewrite IHu.
  - now rewrite IHu1, IHu2.
  - rewrite IHu1, IHu2. unfold SetTheory.imaxNat, vlevel_imax_nat.
    destruct (vlevel_eval xs u2); reflexivity.
Qed.

Lemma lean_eval xs u :
  Universes.level_eval (lenv xs) (lean u) = vlevel_eval xs u.
Proof.
  induction u; cbn [lean Universes.level_eval vlevel_eval]; try reflexivity.
  - now rewrite IHu.
  - now rewrite IHu1, IHu2.
  - now rewrite IHu1, IHu2.
  - unfold lenv, lkey. now rewrite Nat2N.id.
Qed.

(** A *single* finite vector represents an arbitrary name valuation on
    both terms. This handles repeated parameters, gaps and empty support. *)
Fixpoint width (u : VLevel) : nat :=
  match u with
  | VLZero => 0
  | VLSucc a => width a
  | VLMax a b | VLIMax a b => Nat.max (width a) (width b)
  | VLParam i => S i
  end.

Definition vector (rho : Name -> nat) n :=
  map (fun i => rho (key i)) (seq 0 n).

Lemma vector_eval rho n u : width u <= n ->
  vlevel_eval (vector rho n) u = Level_eval rho (con u).
Proof.
  induction u; cbn [width vlevel_eval con Level_eval]; intro bound.
  - reflexivity.
  - now rewrite IHu.
  - rewrite IHu1, IHu2; [reflexivity|lia|lia].
  - rewrite IHu1, IHu2; [|lia|lia].
    unfold SetTheory.imaxNat, vlevel_imax_nat.
    destruct (Level_eval rho (con u2)); reflexivity.
  - unfold vector. rewrite (@nth_indep nat _ n0 0 (rho (key 0))).
    + rewrite (@map_nth nat nat (fun i => rho (key i)) (seq 0 n) 0 n0), seq_nth; [reflexivity|lia].
    + rewrite length_map, length_seq. lia.
Qed.

Theorem semantics_iff u v :
  (forall rho, Level_eval rho (con u) = Level_eval rho (con v)) <->
  vlevel_equiv u v.
Proof.
  split.
  - intros h xs. rewrite <- !con_eval. apply h.
  - intros h rho. specialize (h (vector rho (Nat.max (width u) (width v)))).
    rewrite !vector_eval in h by lia. exact h.
Qed.

Definition con_check u v := isEquiv (con u) (con v).
Definition lean_check fuel u v := Universes.level_equiv fuel (lean u) (lean v).

Theorem comparison_sound u v :
  con_check u v = Some true \/ (exists fuel, lean_check fuel u v = L.Accept true) ->
  vlevel_equiv u v.
Proof.
  intros [hc|[fuel hl]].
  - apply semantics_iff. exact (@isEquiv_sound _ _ hc).
  - intro xs. rewrite <- !lean_eval.
    exact (@UniverseSoundness.level_equiv_sound fuel (lenv xs) _ _ hl).
Qed.

(** A positive comparison from either implementation gives a typed
    derivation, without an injectivity or a model hypothesis. *)
Theorem sort_rule E U G u v :
  vlevel_wf U u -> vlevel_wf U v ->
  con_check u v = Some true \/ (exists fuel, lean_check fuel u v = L.Accept true) ->
  VIsDefEq E U G (VSort u) (VSort v) (VSort (VLSucc u)).
Proof. intros hu hv h. apply VDF_sortDF; [exact hu|exact hv|exact (comparison_sound u v h)]. Qed.

Theorem prop_exact u :
  con_check u VLZero = Some true <-> vlevel_equiv u VLZero.
Proof.
  split.
  - intro h. apply comparison_sound. now left.
  - intro h. apply isEquiv_zero_iff. apply simplify_zero_iff.
    exact (proj2 (semantics_iff u VLZero) h (fun _ => 1)).
Qed.

Theorem cnf_semantics {n} (phi : CNF n) :
  (forall rho, Level_eval rho (con (small n)) = Level_eval rho (con (big phi)))
    <-> ~ Sat phi.
Proof. rewrite semantics_iff. apply equiv_iff_unsat. Qed.

Theorem sat_excludes_both {n} (phi : CNF n) :
  Sat phi ->
  con_check (small n) (big phi) <> Some true /\
  forall fuel, lean_check fuel (small n) (big phi) <> L.Accept true.
Proof.
  intros hs. split.
  - intro h. apply (proj1 (equiv_iff_unsat phi)); [apply comparison_sound; now left|exact hs].
  - intros fuel h. apply (proj1 (equiv_iff_unsat phi)); [apply comparison_sound; right; now exists fuel|exact hs].
Qed.

Example single_clause_excludes_both :
  con_check (small 1) (big singlePos) <> Some true /\
  forall fuel, lean_check fuel (small 1) (big singlePos) <> L.Accept true.
Proof. apply sat_excludes_both. exact sat_singlePos. Qed.

(** For p = 0 the left arm of max suffices. For p > 0 the right arm
    suffices. Picking one arm before splitting on p loses information. *)
Definition left_level := VLSucc (VLParam 0).
Definition right_level :=
  VLMax (VLSucc VLZero) (VLIMax left_level (VLParam 0)).

Theorem different_verdicts :
  vlevel_equiv left_level right_level /\
  lean_check 7 left_level right_level = L.Accept true /\
  con_check left_level right_level = Some false.
Proof.
  split.
  - intro xs. unfold right_level, left_level. cbn [vlevel_eval].
    unfold vlevel_imax_nat. destruct (nth 0 xs 0); [reflexivity|lia].
  - split; reflexivity.
Qed.

Print Assumptions semantics_iff.
Print Assumptions comparison_sound.
Print Assumptions sort_rule.
Print Assumptions prop_exact.
Print Assumptions cnf_semantics.
Print Assumptions sat_excludes_both.
Print Assumptions single_clause_excludes_both.
Print Assumptions different_verdicts.
