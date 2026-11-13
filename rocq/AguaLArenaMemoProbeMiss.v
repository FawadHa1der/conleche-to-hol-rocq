(** A free-slot result records a complete path of live, nonmatching slots.
    The witness counts iterations without assuming a collision-free table. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaProbeMiss
  AguaLArenaMemoRelation AguaLArenaMemoProbe.
Import ListNotations X64Words AguaL AguaLArenaSlots AguaLArenaProbeMiss AguaLArenaMemoRelation AguaLArenaMemoProbe.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoProbeMiss.
Local Opaque U W add mul eqb getD.
Theorem memo_probe_miss_path sl k1 k2 epoch base count cursor depth slot steps :
  memoProbe sl k1 k2 epoch base count cursor depth=[W 0;slot;steps] ->
  exists distance,slot=add base (walk count cursor distance) /\
    memoProbeWord sl base (walk count cursor distance) (W 0)<>epoch /\
    forall earlier,(earlier<distance)%nat ->
      memoProbeWord sl base (walk count cursor earlier) (W 0)=epoch /\
      ~(memoProbeWord sl base (walk count cursor earlier) (W 1)=k1 /\
        memoProbeWord sl base (walk count cursor earlier) (W 2)=k2).
Proof.
  unfold memoProbe;generalize (Z.to_nat (U count-U depth));intro fuel;revert cursor depth slot steps.
  induction fuel as [|fuel IH];intros cursor depth slot steps Run;[discriminate|].
  cbn [memoProbeFuel] in Run;destruct (U depth<?U count);[|discriminate].
  destruct (eqb (memoProbeWord sl base cursor (W 0)) epoch) eqn:Live.
  - destruct (memoProbeMatch sl k1 k2 base cursor) eqn:Keys.
    + assert (Bad:W 1=W 0) by exact (f_equal (fun xs=>hd (W 0) xs) Run).
      contradiction (zero_not_one (eq_sym Bad)).
    + destruct (IH (probeNext count cursor) (add depth (W 1)) slot steps Run) as [distance [Slot [Free Path]]].
      exists (Datatypes.S distance);rewrite walk_advance;split;[exact Slot|split;[exact Free|]].
      intros earlier Before;destruct earlier as [|earlier].
      * cbn [walk];split;[apply eqb_spec;exact Live|].
        intros [First Second];unfold memoProbeMatch in Keys;rewrite First,Second,!X64Words.eqb_refl in Keys;discriminate.
      * rewrite walk_advance;apply Path;lia.
  - injection Run as Slot Steps;subst slot steps;exists 0%nat;cbn [walk];split;[reflexivity|].
    split;[apply eqb_false;exact Live|intros earlier Impossible;lia].
Qed.
Print Assumptions memo_probe_miss_path.
End AguaLArenaMemoProbeMiss.
