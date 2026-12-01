(** Exact original preparation workspace allocation. Its checked remaining
    capacity entails nonwrapping growth without an assumed length bound. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet AguaLCapacityWords.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet AguaLCapacityWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLIwAlloc.
Definition iwAllocBody:=Seq(Assign 1(Ld64 1(Const(W 200))))
 (Seq(Ite(Compare Ult(Len64 200)(Var 1))(Stop(Const(W 0)))Skip)
 (Seq(Ite(Compare Ult(Binary BSub(Len64 200)(Var 1))(Var 0))(Stop(Const(W 0)))Skip)
 (Seq(St64 1(Const(W 200))(Binary BAdd(Var 1)(Var 0)))(Return[Var 1])))).
Definition exactIwAlloc:=FunDecl 1 2 iwAllocBody.
Definition iwAllocMemory m base amount:=set64 m(tier0 1)(W 200)(add base amount).
Local Opaque U W sub add len64 set64 readWord.
Theorem iw_alloc_body p k s signal final:
 step p k iwAllocBody s=Ok(signal,final)->
 exists base,base=readWord(heap s)(tier0 1)(W 200)/\signal=Returned[base]/\
 heap final=iwAllocMemory(heap s)base(locals s 0)/\
 U base+U(locals s 0)<=Z.of_nat(List.length(words(heap s)(tier0 200)))/\
 U base+U(locals s 0)<wordModulus/\bound(W 200)(words(heap s)(tier0 1))=true.
Proof.
 cbn[iwAllocBody step evalE bind];intro Run.
 destruct(ld64(heap s)(tier0 1)(W 200))as[base|error]eqn:Read;cbn[bind]in Run;[|discriminate].
 cbn[evalC evalE evalCmp evalBin bind locals setLoc Nat.eqb heap]in Run.
 destruct(U(len64(heap s)(tier0 200))<?U base)eqn:Top;cbn[step evalE bind]in Run;[discriminate|].
 cbn[evalC evalE evalCmp evalBin bind locals setLoc Nat.eqb heap]in Run.
 destruct(U(sub(len64(heap s)(tier0 200))base)<?U(locals s 0))eqn:Room;cbn[step evalE evalBin bind]in Run;[discriminate|].
 cbn[locals setLoc Nat.eqb heap]in Run.
 destruct(bound(W 200)(words(heap s)(tier0 1)))eqn:Header;cbn[bind step evalE evalArgs setHeap locals heap setLoc Nat.eqb]in Run;[|discriminate].
 injection Run as Signal Final;subst signal final.
 apply Z.ltb_ge in Top,Room.
 assert(Sub:U(sub(len64(heap s)(tier0 200))base)=U(len64(heap s)(tier0 200))-U base).
 { rewrite sub_unsigned;apply Z.mod_small;pose proof(U_range(len64(heap s)(tier0 200)));pose proof(U_range base);lia. }
 rewrite Sub in Room.
 pose proof(observed_length_le(tier0 200)(heap s))as Length.
 pose proof(U_range(len64(heap s)(tier0 200)))as Range.
 exists base;split;[symmetry;apply front_id_ld64;exact Read|split;[reflexivity|split;[reflexivity|]]].
 split;[lia|split;[lia|reflexivity]].
Qed.
Theorem iw_alloc_execution p fuel name s amount values final:
 lookup p name=Some exactIwAlloc->invoke p(exec p fuel)name[amount]s=Ok(values,final)->
 exists base,values=[base]/\base=readWord(heap s)(tier0 1)(W 200)/\
 final=State(iwAllocMemory(heap s)base amount)(locals s)/\
 U base+U amount<=Z.of_nat(List.length(words(heap s)(tier0 200)))/\
 U base+U amount<wordModulus/\bound(W 200)(words(heap s)(tier0 1))=true.
Proof.
 intros Lookup Run;destruct(@invoke_body p(exec p fuel)name exactIwAlloc[amount]s values final Lookup Run)
 as(signal & last & Body & Values & Final).
 destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)iwAllocBody(State(heap s)(localsInit[amount]))=Ok(signal,last))in Body.
 destruct(iw_alloc_body p(exec p fuel)(State(heap s)(localsInit[amount]))signal last Body)
 as(base & Base & Signal & Heap & Bound & NoWrap & Header).
 subst signal;cbn[retVal]in Values;rewrite Heap in Final.
 exists base;exact(conj Values(conj Base(conj Final(conj Bound(conj NoWrap Header))))).
Qed.
End AguaLIwAlloc.
Print Assumptions AguaLIwAlloc.iw_alloc_execution.
