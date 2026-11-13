(** Successful finite rehash changes only its memo word array, regardless
    of region shape; every other array and every length is preserved. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowthFrame AguaLArenaMemoRehashModel AguaLArenaMemoMoveFrame.
Import ListNotations X64Words AguaL AguaLArenaGrowthFrame AguaLArenaMemoRehashModel AguaLArenaMemoMoveFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoRehashFrame.
Local Opaque U W add eqb memoSlotProbe memoRehashLive.
Theorem memo_rehash_fuel_frame fuel array epoch base count cursor live m final moved :
  memoRehashFuel fuel array epoch base count cursor live m=Some(final,moved) ->
  GrowthFrame (tier0 array) m final.
Proof.
  revert cursor live m final moved;induction fuel as [|fuel IH];intros cursor live m final moved Run;
    cbn [memoRehashFuel] in Run.
  - injection Run as Memory Count;subst final;apply growth_frame_refl.
  - destruct (U cursor<?U base);[|injection Run as Memory Count;subst final;apply growth_frame_refl].
    destruct (memoRehashLive array m epoch cursor);[|eapply IH;exact Run].
    destruct (memoSlotProbe array m (memoRecordWord array m cursor 1) (memoRecordWord array m cursor 2) epoch base count)
      as [|flag rest];[discriminate|].
    destruct (eqb flag (W 0));[|discriminate].
    eapply growth_frame_trans;[apply memo_move_frame|eapply IH;exact Run].
Qed.
Theorem memo_rehash_frame array epoch base count cursor live m final moved :
  memoRehash array epoch base count cursor live m=Some(final,moved) -> GrowthFrame (tier0 array) m final.
Proof. unfold memoRehash;apply memo_rehash_fuel_frame. Qed.
Print Assumptions memo_rehash_frame.
End AguaLArenaMemoRehashFrame.
