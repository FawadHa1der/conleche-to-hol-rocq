(** Unknown original inductive member slots are rejected by the real
    dispatcher; a successful call cannot contain an unrecognized field. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLRestoreStep AguaLFirstCallAccepted
 AguaLFrontInductiveSlotCode AguaLFrontInductiveSlotExecution AguaLFrontInductiveMemberCode
 AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth.
Import ListNotations X64Words AguaL AguaLRestoreStep AguaLFirstCallAccepted
 AguaLFrontInductiveSlotCode AguaLFrontInductiveSlotExecution AguaLFrontInductiveMemberCode
 AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMemberUnknown.
Local Opaque U W eqb invoke exec.
Theorem ind_member_unknown_run p fuel name s kind base position key start offset element:
 lookup p name=Some exactIndMember->lookup p "ind_slot"=Some exactIndSlot->
 indSlotValues kind key=[W 0;offset;element]->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name[kind;base;position;key;start]s=Error(Aborted(W 0)).
Proof.
 intros Code Slot Meaning;unfold invoke at 1;rewrite Code.
 change(restoreStep p(exec p(Datatypes.S fuel))indMemberBody s(localsInit[kind;base;position;key;start])=Error(Aborted(W 0))).
 unfold indMemberBody;rewrite(restore_call p(exec p(Datatypes.S fuel))[5%nat;6%nat;7%nat]"ind_slot"[Var 0;Var 3]
 indMemberTail s(localsInit[kind;base;position;key;start])[kind;key])by reflexivity.
 rewrite(ind_slot_invoke p fuel "ind_slot" s kind key Slot),Meaning;cbn[bind].
 unfold restoreStep,indMemberTail;do 7 normalize_member_goal;reflexivity.
Qed.
Theorem ind_member_unknown_rejected p fuel name s kind base position key start offset element values final:
 lookup p name=Some exactIndMember->lookup p "ind_slot"=Some exactIndSlot->
 indSlotValues kind key=[W 0;offset;element]->
 invoke p(exec p fuel)name[kind;base;position;key;start]s<>Ok(values,final).
Proof.
 intros Code Slot Meaning Run;destruct fuel as[|fuel].
 - exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - destruct fuel as[|fuel].
   + eapply invoke_one_call_rejected;[exact Code|exact Run].
   + rewrite(ind_member_unknown_run p fuel name s kind base position key start offset element Code Slot Meaning)in Run;discriminate.
Qed.
End AguaLFrontInductiveMemberUnknown.
Print Assumptions AguaLFrontInductiveMemberUnknown.ind_member_unknown_rejected.
