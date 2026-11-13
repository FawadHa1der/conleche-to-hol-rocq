(** A successful memo probe identifies a live slot with the exact two-word
    key. Its cursor remains in the bounded region through every collision. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots
  AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoProbe.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots
  AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoProbe.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoProbeHit.
Local Opaque U W add mul eqb getD.
Theorem memo_home_bounded k1 k2 n : 0<U n -> U (memoHome k1 k2 n)<U n.
Proof.
  intro Positive;unfold memoHome;cbn [evalBin].
  set (mixed:=mul (add k1 (mul k2 golden)) golden).
  pose proof (U_range mixed) as Range;pose proof (U_range n) as NRange.
  assert (Product:0<=U mixed*U n/wordModulus<U n).
  { split;[apply Z.div_pos;unfold wordModulus in *;nia|apply Z.div_lt_upper_bound;unfold wordModulus in *;nia]. }
  change (U (W (U mixed*U n/wordModulus))<U n);rewrite U_W,Z.mod_small by lia;exact (proj2 Product).
Qed.
Theorem memo_probe_hit sl k1 k2 epoch base count cursor depth slot steps :
  U cursor<U count -> memoProbe sl k1 k2 epoch base count cursor depth=[W 1;slot;steps] ->
  exists j,U j<U count /\ slot=add base j /\ U steps<U count /\
    memoProbeWord sl base j (W 0)=epoch /\ memoProbeWord sl base j (W 1)=k1 /\ memoProbeWord sl base j (W 2)=k2.
Proof.
  unfold memoProbe;generalize (Z.to_nat (U count-U depth));intro fuel;revert cursor depth slot steps.
  induction fuel as [|fuel IH];intros cursor depth slot steps Index Run;[discriminate|].
  cbn [memoProbeFuel] in Run;destruct (U depth<?U count) eqn:Inside;[|discriminate].
  destruct (eqb (memoProbeWord sl base cursor (W 0)) epoch) eqn:Live.
  - destruct (memoProbeMatch sl k1 k2 base cursor) eqn:Keys.
    + injection Run as Slot Steps;subst slot steps;exists cursor;split;[exact Index|split;[reflexivity|]].
      split;[apply Z.ltb_lt;exact Inside|];split;[apply eqb_spec;exact Live|].
      unfold memoProbeMatch in Keys;apply andb_true_iff in Keys as [K1 K2];split;apply eqb_spec;assumption.
    + eapply IH;[apply probe_next_bounded;exact Index|exact Run].
  - assert (Bad:W 0=W 1) by exact (f_equal (fun xs=>hd (W 0) xs) Run).
    contradiction (zero_not_one Bad).
Qed.
Print Assumptions memo_probe_hit.
End AguaLArenaMemoProbeHit.
