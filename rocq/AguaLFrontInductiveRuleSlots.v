(** The original rule dispatch selects exactly ctor/nfields/rhs offsets;
    every other key has the real rejecting reader code zero. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLFrontInductiveSlotCode.
Import ListNotations X64Words AguaLFrontInductiveSlotCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleSlots.
Definition indRuleOffset key:option word:=if U key=?10 then Some(W 0)else
 if U key=?36 then Some(W 1)else if U key=?52 then Some(W 2)else None.
Local Opaque U W.
Theorem ind_rule_slot key:indSlotValues(W 3)key=match indRuleOffset key with
 |Some offset=>[W 1;offset;W 0]|None=>[W 0;W 0;W 0]end.
Proof.
 unfold indSlotValues,indRuleOffset;change(U(W 3))with 3;cbn;
 repeat rewrite Bool.andb_false_r;cbn;
 destruct(U key=?10),(U key=?36),(U key=?52);reflexivity.
Qed.
Theorem ind_rule_offset_bound key offset:indRuleOffset key=Some offset->U offset<3.
Proof.
 unfold indRuleOffset;destruct(U key=?10);[intro Equal;injection Equal as <-;change(0<3);lia|].
 destruct(U key=?36);[intro Equal;injection Equal as <-;change(1<3);lia|].
 destruct(U key=?52);[intro Equal;injection Equal as <-;change(2<3);lia|discriminate].
Qed.
End AguaLFrontInductiveRuleSlots.
Print Assumptions AguaLFrontInductiveRuleSlots.ind_rule_offset_bound.
