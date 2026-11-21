(** Every actual scalar/list routing arm is the selected original reader
    invocation, including errors and restoration of the outer caller locals. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLCallReframe AguaLRestoreStep AguaLFrontInductiveMemberReframe
 AguaLFrontInductiveSlotCode AguaLFrontInductiveSlotExecution AguaLFrontInductiveMemberCode.
Import ListNotations X64Words AguaL AguaLStage AguaLCallReframe AguaLRestoreStep AguaLFrontInductiveMemberReframe
 AguaLFrontInductiveSlotCode AguaLFrontInductiveSlotExecution AguaLFrontInductiveMemberCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMemberLeaf.
Inductive IndLeafReader:=IndLeafNatural|IndLeafOptional|IndLeafBool|IndLeafDropBool|IndLeafParams|IndLeafDropList|IndLeafIds.
Definition indLeafCode leaf:=match leaf with
 |IndLeafNatural=>W 1|IndLeafOptional=>W 6|IndLeafBool=>W 2|IndLeafDropBool=>W 8
 |IndLeafParams=>W 3|IndLeafDropList=>W 4|IndLeafIds=>W 5 end.
Definition indLeafName leaf:=match leaf with
 |IndLeafNatural|IndLeafOptional=>"ind_num"|IndLeafBool|IndLeafDropBool=>"ind_bool"|_=>"ind_nlist"end.
Definition indLeafArgs leaf kind base position start offset:=match leaf with
 |IndLeafNatural|IndLeafOptional=>[kind;base;position;start;indLeafCode leaf;offset]
 |_=>[kind;base;start;indLeafCode leaf;offset]end.
Local Opaque U W eqb invoke exec.
Ltac normalize_member_goal:=
 repeat match goal with|-context[eqb(W ?a)(W ?b)]=>
 let value:=eval vm_compute in(eqb(W a)(W b))in change(eqb(W a)(W b))with value end;
 cbn[bind step evalC evalCmp evalE evalArgs heap locals localsInit nth setLocs setLoc assignLocals Nat.eqb hd tl retVal].
Theorem ind_member_leaf_run p fuel name s kind base position key start leaf offset element:
 lookup p name=Some exactIndMember->lookup p "ind_slot"=Some exactIndSlot->
 indSlotValues kind key=[indLeafCode leaf;offset;element]->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name[kind;base;position;key;start]s=
 firstCallResult(invoke p(exec p(Datatypes.S fuel))(indLeafName leaf)(indLeafArgs leaf kind base position start offset)s).
Proof.
 intros Code Slot Meaning;unfold invoke at 1;rewrite Code.
 change(restoreStep p(exec p(Datatypes.S fuel))indMemberBody s(localsInit[kind;base;position;key;start])=
 firstCallResult(invoke p(exec p(Datatypes.S fuel))(indLeafName leaf)(indLeafArgs leaf kind base position start offset)s)).
 unfold indMemberBody;rewrite(restore_call p(exec p(Datatypes.S fuel))[5%nat;6%nat;7%nat]"ind_slot"[Var 0;Var 3]
 indMemberTail s(localsInit[kind;base;position;key;start])[kind;key])by reflexivity.
 rewrite(ind_slot_invoke p fuel "ind_slot" s kind key Slot),Meaning;cbn[bind].
 destruct leaf;cbn[indLeafName indLeafArgs indLeafCode].
 all:unfold restoreStep;unfold indMemberTail;normalize_member_goal;normalize_member_goal;normalize_member_goal.
 all:match goal with|-context[invoke ?program ?interpreter ?callee ?args(State(heap ?caller)?ls)]=>
 rewrite(member_invoke_reframe program interpreter callee args caller ls)end.
 all:match goal with|-_=firstCallResult(invoke ?program ?interpreter ?callee ?args ?caller)=>
 destruct(invoke program interpreter callee args caller)as[[values after]|error]eqn:Call;
 normalize_member_goal;[|reflexivity];
 pose proof(@invoke_locals program interpreter callee args caller values after Call)as Locals
 end.
 all:cbn[firstCallResult];normalize_member_goal;rewrite <-Locals;destruct after;reflexivity.
Qed.
End AguaLFrontInductiveMemberLeaf.
Print Assumptions AguaLFrontInductiveMemberLeaf.ind_member_leaf_run.
