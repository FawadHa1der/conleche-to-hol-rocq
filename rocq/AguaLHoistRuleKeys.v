(** The RHS key sequence is read from successive eleven-word permanent
    records. Hoist updates preserve these concrete fields. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLHoistFrame AguaLHoistRulesGo.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistFrame AguaLHoistRulesGo.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistRuleKeys.
Fixpoint RuleKeys m base cursor keys:=match keys with
 |[]=>True
 |key::rest=>ruleKey m base cursor=key/\RuleKeys m base(add cursor(W 1))rest end.
Theorem frame m final base keys:HoistFrame m final->forall cursor,RuleKeys m base cursor keys->RuleKeys final base cursor keys.
Proof.
 intros Frame;induction keys as[|key rest IH];intros cursor Keys;[exact I|].
 destruct Keys as[Head Tail];split;[|apply IH;exact Tail].
 unfold ruleKey,readWord in *;rewrite(hoist_frame_arrays _ _ Frame(tier0 68))by(cbv[arr tier0];lia||discriminate);exact Head.
Qed.
End AguaLHoistRuleKeys.
Print Assumptions AguaLHoistRuleKeys.frame.
