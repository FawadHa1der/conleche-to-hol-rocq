(** The original two-node lv_eq path compares exactly against source zero.
    Different constructor tags return false; two zero triples take both
    actual same-handle child shortcuts and preserve the heap. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaLevelStores AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelEqualCode AguaLLevelEqualZeroChildren AguaLLevelZeroMeaning.
Import ListNotations X64Words AguaL AguaLArenaLevelStores AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelEqualCode AguaLLevelEqualZeroChildren AguaLLevelZeroMeaning.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelEqualZeroNodes.
Local Opaque invoke exec.
Theorem level_equal_zero_nodes p fuel levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lv_eq"=Some exactLevelEqual->LevelStores levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 0)value->RuntimeLevelRead levels(heap s)(locals s 1)Syntax.LZero->
 step p(exec p fuel)levelEqualNodes s=Ok(signal,final)->heap final=heap s/\signal=Returned[zeroReply value].
Proof.
 intros NodeLookup Lookup Stores Left Right Run.
 destruct(runtime_call_sequence p(exec p fuel)[2%nat;3%nat;4%nat]"lv_node"[Var 0]_ s[locals s 0]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 0)value values after NodeLookup Stores Left Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values.
 destruct(runtime_call_sequence p(exec p fuel)[5%nat;6%nat;7%nat]"lv_node"[Var 1]_
 (setLocs s[2%nat;3%nat;4%nat][W(sourceLevelTag value);lhs;rhs])[locals s 1]signal final eq_refl Tail)
 as[values[after[Call2 Tail2]]].
 destruct(runtime_level_view p fuel levels(setLocs s[2%nat;3%nat;4%nat][W(sourceLevelTag value);lhs;rhs])(locals s 1)Syntax.LZero values after NodeLookup Stores Right Call2)
 as[After[rl[rr[Values Fields2]]]].
 cbn[RuntimeLevelPayload]in Fields2;destruct Fields2 as[-> ->];subst after values.
 cbn[sourceLevelTag]in Tail2;destruct value as[|child|a b|a b|name];cbn[sourceLevelTag RuntimeLevelPayload]in Fields,Tail2;cbn[zeroReply].
 - destruct Fields as[-> ->];apply runtime_skip_branch in Tail2;[|reflexivity];apply runtime_skip_branch in Tail2;[|reflexivity].
   exact(level_equal_zero_children p fuel(setLocs(setLocs s[2%nat;3%nat;4%nat][W 0;W 0;W 0])[5%nat;6%nat;7%nat][W 0;W 0;W 0])signal final Lookup eq_refl eq_refl eq_refl eq_refl Tail2).
 - apply runtime_immediate_return with(values:=[W 0])in Tail2;[|reflexivity|reflexivity];destruct Tail2 as[Signal Final];subst final;split;[reflexivity|exact Signal].
 - apply runtime_immediate_return with(values:=[W 0])in Tail2;[|reflexivity|reflexivity];destruct Tail2 as[Signal Final];subst final;split;[reflexivity|exact Signal].
 - apply runtime_immediate_return with(values:=[W 0])in Tail2;[|reflexivity|reflexivity];destruct Tail2 as[Signal Final];subst final;split;[reflexivity|exact Signal].
 - apply runtime_immediate_return with(values:=[W 0])in Tail2;[|reflexivity|reflexivity];destruct Tail2 as[Signal Final];subst final;split;[reflexivity|exact Signal].
Qed.
End AguaLLevelEqualZeroNodes.
Print Assumptions AguaLLevelEqualZeroNodes.level_equal_zero_nodes.
