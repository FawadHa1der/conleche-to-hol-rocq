(** Execution of the literal three sparse clears, retaining each actual guard. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaMemoClearCode AguaLArenaMemoClearInvoke AguaLFrontResetCode.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaMemoClearCode AguaLArenaMemoClearInvoke AguaLFrontResetCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontResetCalls.
Definition ClearAccepted schema m:=
 eqb(add(readWord m(tier0 1)(memoControl schema))(W 2))(W 0)=false /\
 bound(memoControl schema)(words m(tier0 1))=true /\
 bound(add(memoControl schema)(W 1))(words m(tier0 1))=true.
Definition resetSparseMemory m:=memoClearMemory(MemoSchema 74(W 68))
 (memoClearMemory(MemoSchema 73(W 66))(memoClearMemory(MemoSchema 72(W 64))m)).
Definition ResetSparseAccepted m:=
 ClearAccepted(MemoSchema 72(W 64))m /\
 ClearAccepted(MemoSchema 73(W 66))(memoClearMemory(MemoSchema 72(W 64))m) /\
 ClearAccepted(MemoSchema 74(W 68))(memoClearMemory(MemoSchema 73(W 66))(memoClearMemory(MemoSchema 72(W 64))m)).
Local Opaque W add U memoClearMemory.
Theorem front_reset_calls p fuel names levels exprs s signal final:
 lookup p names=Some(exactMemoClear(MemoSchema 72(W 64)))->
 lookup p levels=Some(exactMemoClear(MemoSchema 73(W 66)))->
 lookup p exprs=Some(exactMemoClear(MemoSchema 74(W 68)))->
 step p(exec p fuel)(frontResetCalls names levels exprs)s=Ok(signal,final)->
 signal=Returned[W 0]/\heap final=resetSparseMemory(heap s)/\ResetSparseAccepted(heap s).
Proof.
 intros Names Levels Exprs Run;cbn[frontResetCalls step evalArgs bind]in Run.
 destruct(invoke p(exec p fuel)names[]s)as[[nv ns]|error]eqn:Name;cbn[bind]in Run;[|discriminate].
 destruct(memo_clear_invoke p names(MemoSchema 72(W 64))fuel s nv ns Names Name)as[NV[NS NG]].
 subst nv ns;cbn[setLocs hd tl]in Run.
 set(nready:=setLoc(setHeap s(memoClearMemory(MemoSchema 72(W 64))(heap s)))0(W 0))in *.
 destruct(invoke p(exec p fuel)levels[]nready)as[[lv ls]|error]eqn:Level;cbn[bind]in Run;[|discriminate].
 destruct(memo_clear_invoke p levels(MemoSchema 73(W 66))fuel nready lv ls Levels Level)as[LV[LS LG]].
 subst lv ls;cbn[setLocs hd tl]in Run.
 set(lready:=setLoc(setHeap nready(memoClearMemory(MemoSchema 73(W 66))(heap nready)))0(W 0))in *.
 destruct(invoke p(exec p fuel)exprs[]lready)as[[ev es]|error]eqn:Expr;cbn[bind]in Run;[|discriminate].
 destruct(memo_clear_invoke p exprs(MemoSchema 74(W 68))fuel lready ev es Exprs Expr)as[EV[ES EG]].
 subst ev es;cbn[step evalArgs evalE bind]in Run.
 injection Run as Signal Final;subst signal final.
 split;[reflexivity|split;[reflexivity|exact(conj NG(conj LG EG))]].
Qed.
End AguaLFrontResetCalls.
Print Assumptions AguaLFrontResetCalls.front_reset_calls.
