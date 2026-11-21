(** Successful member calls derive the actual reader call and sufficient
    execution depth; no reader invocation or fuel lower bound is supplied. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFirstCallAccepted
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf.
Import ListNotations X64Words AguaL AguaLFirstCallAccepted
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMemberDepth.
Theorem invoke_one_call_rejected p name nparams nlocals slots callee exprs tail args s values final:
 lookup p name=Some(FunDecl nparams nlocals(Seq(Call slots callee exprs)tail))->
 invoke p(exec p(Datatypes.S O))name args s<>Ok(values,final).
Proof.
 intros Code Run;unfold invoke at 1 in Run;rewrite Code in Run;cbn[body exec step bind]in Run.
 destruct(evalArgs exprs(State(heap s)(localsInit args)))as[actual|error];cbn[bind]in Run;[|discriminate].
 unfold invoke in Run;destruct(lookup p callee);discriminate.
Qed.
Theorem ind_member_leaf_call p fuel name s kind base position key start leaf offset element returned final:
 lookup p name=Some exactIndMember->lookup p "ind_slot"=Some exactIndSlot->
 indSlotValues kind key=[indLeafCode leaf;offset;element]->
 invoke p(exec p fuel)name[kind;base;position;key;start]s=Ok(returned,final)->
 exists remaining values,fuel=Datatypes.S(Datatypes.S remaining)/\
 invoke p(exec p(Datatypes.S remaining))(indLeafName leaf)(indLeafArgs leaf kind base position start offset)s=Ok(values,final)/\
 returned=[hd(W 0)values].
Proof.
 intros Code Slot Meaning Run;destruct fuel as[|fuel].
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - destruct fuel as[|fuel].
   + exfalso;eapply invoke_one_call_rejected;[exact Code|exact Run].
   + rewrite(ind_member_leaf_run p fuel name s kind base position key start leaf offset element Code Slot Meaning)in Run.
     destruct(first_call_accepted _ returned final Run)as[values[Call Returned]].
     exists fuel,values;split;[reflexivity|split;assumption].
Qed.
End AguaLFrontInductiveMemberDepth.
Print Assumptions AguaLFrontInductiveMemberDepth.ind_member_leaf_call.
