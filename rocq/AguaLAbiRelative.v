(** The ABI's finite check proves that its table-relative word array is
    declared and last. This is derived from the check, not imposed on the
    generic compiler's conditional relative-address invariant. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import AguaL AguaLFunctionTrees AguaLTable AguaLTableFacts AguaLAbiLayout AguaLAbiGeometry.
Import AguaLFunctionTrees AguaLTable AguaLTableFacts AguaLAbiLayout AguaLAbiGeometry.
Set Implicit Arguments.
Module AguaLAbiRelative.
Theorem table_relative_identity t a c : tbl64 t a=Some c ->
  exists id,tbl t=Some (id,c) /\ a=AguaL.tier0 id.
Proof.
  destruct a as [a high]; unfold tbl64; cbn [AguaL.hi AguaL.arr].
  destruct (tbl t) as [[id off]|] eqn:Table; [|discriminate].
  destruct high; [discriminate|]; cbn [negb andb].
  destruct (Nat.eqb a id) eqn:Same; [|discriminate].
  apply Nat.eqb_eq in Same; subst a; intro Value; inversion Value; subst off.
  exists id; auto.
Qed.
Theorem checked_relative t a c : abiTabOk t=true -> tbl64 t a=Some c ->
  tableSaveEnd t<=c /\ c+8*min64 t a<=2^31 /\ dom64 t a=true /\ pos64 t a=nb t+nw t-1.
Proof.
  intros Check Relative; destruct (@table_relative_identity t a c Relative) as [id [Table Identity]]; subst a.
  destruct (@abi_table_checked t Check) as [NB [Size [Need Checked]]].
  unfold abiTblOk in Checked; rewrite Table in Checked; apply andb_true_iff in Checked as [Bounds Positions].
  apply andb_true_iff in Bounds as [Before After]; apply Nat.leb_le in Before,After.
  apply andb_true_iff in Positions as [Position Word]; apply Nat.ltb_lt in Word.
  destruct (treeFind (arrayCode (AguaL.tier0 id)) (lmap t)) as [p|] eqn:Find; [|discriminate].
  apply Nat.eqb_eq in Position; subst p; split; [exact Before|split; [exact After|]].
  unfold dom64,pos64; rewrite Find; split; [apply Nat.leb_le; lia|reflexivity].
Qed.
Theorem relative_arrays_unique t a b c d : tbl64 t a=Some c -> tbl64 t b=Some d -> a=b.
Proof.
  intros A B; destruct (@table_relative_identity t a c A) as [i [Table Eq]],
    (@table_relative_identity t b d B) as [j [Table' Eq']].
  rewrite Table in Table'; inversion Table'; subst j; congruence.
Qed.
Theorem abi_slots_at_least_two t : abiTabOk t=true -> 2<=nslot t.
Proof.
  intro Check; destruct (@abi_table_checked t Check) as [NB [Size [Need Relative]]].
  unfold nslot; rewrite slot_index by exact NB.
  destruct (tbl t) as [[a c]|] eqn:Table; [|lia].
  unfold abiTblOk in Relative; rewrite Table in Relative.
  apply andb_true_iff in Relative as [_ Position]; apply andb_true_iff in Position as [_ Word].
  apply Nat.ltb_lt in Word; lia.
Qed.
Print Assumptions checked_relative.
Print Assumptions abi_slots_at_least_two.
End AguaLAbiRelative.
