(** A computable version of the upstream rehash prefix map. A key is present
    exactly when a live, non-tombstone old record occurs before the cursor. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaMemoLayout AguaLArenaMemoRelation.
Import X64Words AguaL AguaLArenaSlots AguaLArenaMemoLayout AguaLArenaMemoRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMemoPrefix.
Definition memoSeenSlot schema m epoch base key slot :=
  (U base<=?U slot) && (eqb (memoSlotStamp schema m slot) epoch &&
    (negb (eqb (memoKey1 schema m slot) tombstone) && eqb key (memoKey1 schema m slot))).
Fixpoint memoSeenFuel fuel schema m epoch base key := match fuel with
| O=>false
| Datatypes.S fuel=>memoSeenFuel fuel schema m epoch base key ||
    memoSeenSlot schema m epoch base key (W (Z.of_nat fuel))
end.
Definition memoSeen schema m epoch base cursor key := memoSeenFuel (Z.to_nat (U cursor)) schema m epoch base key.
Definition memoPrefixMap schema m (table:word->option word) epoch base cursor key :=
  if memoSeen schema m epoch base cursor key then table key else None.
Local Opaque U W add eqb.
Lemma memo_seen_fuel fuel schema m epoch base key :
  memoSeenFuel fuel schema m epoch base key=true <->
  exists n,(n<fuel)%nat /\ memoSeenSlot schema m epoch base key (W (Z.of_nat n))=true.
Proof.
  induction fuel as [|fuel IH];cbn [memoSeenFuel].
  - split;[discriminate|intros [n [Less _]];lia].
  - rewrite Bool.orb_true_iff,IH;split.
    + intros [[n [Less Seen]]|Seen];[exists n;split;[lia|exact Seen]|exists fuel;split;[lia|exact Seen]].
    + intros [n [Less Seen]];destruct (Nat.eq_dec n fuel) as [Same|Earlier];[right;subst n;exact Seen|left;exists n;split;[lia|exact Seen]].
Qed.
Theorem memo_seen_slot schema m epoch base key slot : memoSeenSlot schema m epoch base key slot=true <->
  U base<=U slot /\ memoSlotStamp schema m slot=epoch /\ memoKey1 schema m slot<>tombstone /\ key=memoKey1 schema m slot.
Proof.
  unfold memoSeenSlot;repeat rewrite Bool.andb_true_iff;
    rewrite Z.leb_le,Bool.negb_true_iff,!eqb_spec,eqb_false;tauto.
Qed.
Theorem memo_seen_spec schema m epoch base cursor key : memoSeen schema m epoch base cursor key=true <->
  exists slot,U base<=U slot /\ U slot<U cursor /\ memoSlotStamp schema m slot=epoch /\
    memoKey1 schema m slot<>tombstone /\ key=memoKey1 schema m slot.
Proof.
  unfold memoSeen;rewrite memo_seen_fuel;split.
  - intros [n [Less Seen]];apply memo_seen_slot in Seen;exists (W (Z.of_nat n));destruct Seen as [Base [Live [Allowed Key]]].
    split;[exact Base|split;[|auto]].
    assert (Bound:0<=Z.of_nat n<wordModulus).
    { pose proof (U_range cursor);rewrite <- (Z2Nat.id (U cursor)) in H by lia;lia. }
    rewrite U_W,Z.mod_small by lia;pose proof (U_range cursor);rewrite <- (Z2Nat.id (U cursor)) by lia;lia.
  - intros [slot [Base [Less [Live [Allowed Key]]]]];exists (Z.to_nat (U slot));split.
    + apply Z2Nat.inj_lt;try exact (proj1 (U_range _));exact Less.
    + rewrite Z2Nat.id by exact (proj1 (U_range slot));rewrite W_U;apply memo_seen_slot;auto.
Qed.
Theorem memo_seen_step schema m epoch base cursor key : U cursor+1<wordModulus ->
  memoSeen schema m epoch base (add cursor (W 1)) key=
    (memoSeen schema m epoch base cursor key || memoSeenSlot schema m epoch base key cursor).
Proof.
  intro Bound;unfold memoSeen;rewrite add_unsigned,one_unsigned,Z.mod_small by (pose proof (U_range cursor);lia).
  replace (Z.to_nat (U cursor+1)) with (Datatypes.S (Z.to_nat (U cursor))) by (pose proof (U_range cursor);lia).
  cbn [memoSeenFuel];rewrite Z2Nat.id by exact (proj1 (U_range cursor));rewrite W_U;reflexivity.
Qed.
Print Assumptions memo_seen_spec.
Print Assumptions memo_seen_step.
End AguaLFrontMemoPrefix.
