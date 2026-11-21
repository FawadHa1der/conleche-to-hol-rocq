(** Literal interning retains every existing physical key, installs the queried
    key in the selected tier, and preserves valid natural/string tags. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaLiteralRawRecord AguaLArenaLiteralRawPhysical AguaLArenaLiteralRawProjection AguaLArenaLiteralInternModel.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaLiteralRawRecord AguaLArenaLiteralRawPhysical AguaLArenaLiteralRawProjection AguaLArenaLiteralInternModel.
Unset Implicit Arguments.
Module AguaLArenaLiteralInternExtends.
Theorem literal_intern_extends key dd on persistent scratch:
 let '(_,persistent',scratch'):=literalInternModel key dd on persistent scratch in
 NodesExtend literalRawKey(handle ExprKind)word persistent persistent' /\NodesExtend literalRawKey(handle ExprKind)word scratch scratch'.
Proof.
 unfold literalInternModel;destruct(find literalRawEq persistent key);[split;apply nodes_extend_refl|].
 destruct on;[destruct(find literalRawEq scratch key)|];split;first[apply nodes_extend_refl|apply nodes_extend_push].
Qed.
Theorem literal_intern_key key dd on persistent scratch:
 let '(h,persistent',scratch'):=literalInternModel key dd on persistent scratch in
 find literalRawEq persistent' key=Some h \/(on=true /\find literalRawEq scratch' key=Some h).
Proof.
 unfold literalInternModel;destruct(find literalRawEq persistent key)eqn:P;[left;exact P|].
 destruct on;[destruct(find literalRawEq scratch key)eqn:S|].
 - right;split;[reflexivity|exact S].
 - right;split;[reflexivity|];rewrite(@find_push literalRawKey(handle ExprKind)word literalRawEq scratch key dd _ key literal_raw_eq_law).
   rewrite(@eqb_refl literalRawKey literalRawEq literal_raw_eq_law);reflexivity.
 - left;rewrite(@find_push literalRawKey(handle ExprKind)word literalRawEq persistent key dd _ key literal_raw_eq_law).
   rewrite(@eqb_refl literalRawKey literalRawEq literal_raw_eq_law);reflexivity.
Qed.
Theorem literal_intern_valid key dd on persistent scratch value:
 LiteralRawValid persistent->LiteralRawValid scratch->literalRawValue key=Some value->
 let '(_,persistent',scratch'):=literalInternModel key dd on persistent scratch in
 LiteralRawValid persistent' /\LiteralRawValid scratch'.
Proof.
 intros P S Value;unfold literalInternModel;destruct(find literalRawEq persistent key);[exact(conj P S)|].
 destruct on;[destruct(find literalRawEq scratch key)|];split;try assumption;eapply literal_raw_valid_push; eassumption.
Qed.
End AguaLArenaLiteralInternExtends.
Print Assumptions AguaLArenaLiteralInternExtends.literal_intern_valid.
