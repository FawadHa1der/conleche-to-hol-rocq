(** Exact source required mask: the ignored all field (bit zero) is optional.
    The remaining ten required fields suffice for complete stored metadata. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import AguaLFrontInductiveRecStored.
Import AguaLFrontInductiveRecStored.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecRequired.
Theorem rec_seen_required m base seen record:
 RecSeen m base seen record->Nat.land seen 2046=2046->RecStored m base record.
Proof.
 intros Seen Complete index Bound;destruct index as[|index];[exact I|].
 apply Seen;[exact Bound|].
 pose proof(f_equal(fun n=>Nat.testbit n(S index))Complete)as Bit;cbn beta in Bit;rewrite Nat.land_spec in Bit.
 assert(Mask:Nat.testbit 2046(S index)=true).
 { do 10(destruct index as[|index];[reflexivity|]);lia. }
 rewrite Mask,Bool.andb_true_r in Bit;exact Bit.
Qed.
End AguaLFrontInductiveRecRequired.
Print Assumptions AguaLFrontInductiveRecRequired.rec_seen_required.
