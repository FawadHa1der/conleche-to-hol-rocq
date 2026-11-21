(** The original slot computation routes ID lists only to non-rule records.
    This discharges separation of their record and list arrays. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLFrontInductiveSlotCode.
Import ListNotations X64Words AguaLFrontInductiveSlotCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMemberIdsKind.
Local Opaque word W U.
Theorem ind_slot_ids_nonrule kind key offset element:
 indSlotValues kind key=[W 5;offset;element]->U kind<>3.
Proof.
 intros Meaning Kind;unfold indSlotValues in Meaning;rewrite Kind in Meaning.
 cbn in Meaning;repeat rewrite Bool.andb_false_r in Meaning;cbn in Meaning.
 repeat match type of Meaning with context[if ?test then _ else _]=>destruct test eqn:?;cbn in Meaning end;
 pose proof(f_equal(fun values:list word=>U(hd(W 0)values))Meaning)as First;
 cbn[hd]in First;vm_compute in First;discriminate.
Qed.
End AguaLFrontInductiveMemberIdsKind.
Print Assumptions AguaLFrontInductiveMemberIdsKind.ind_slot_ids_nonrule.
