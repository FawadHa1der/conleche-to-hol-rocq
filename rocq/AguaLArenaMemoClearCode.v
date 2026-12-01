(** The original stamped memo clear increments the epoch and zeroes its
    live count. Its overflow guard is retained exactly. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceState AguaLArenaMemory AguaLArenaMemoLayout AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceState AguaLArenaMemory AguaLArenaMemoLayout AguaLFrontIdGet.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoClearCode.
Definition memoClearBody schema:=
 Seq(Ite(Compare Eq(Binary BAdd(Ld64 1(Const(memoControl schema)))(Const(W 2)))(Const(W 0)))(Stop(Const(W 0)))Skip)
 (Seq(St64 1(Const(memoControl schema))(Binary BAdd(Ld64 1(Const(memoControl schema)))(Const(W 1))))
 (Seq(St64 1(Const(add(memoControl schema)(W 1)))(Const(W 0)))(Return[Const(W 0)]))).
Definition exactMemoClear schema:=FunDecl 0 0(memoClearBody schema).
Definition memoClearMemory schema m:=set64
 (set64 m(tier0 1)(memoControl schema)(add(readWord m(tier0 1)(memoControl schema))(W 1)))
 (tier0 1)(add(memoControl schema)(W 1))(W 0).
Local Opaque U W add ld64 set64.
Theorem memo_clear_body p k schema s signal final:
 step p k(memoClearBody schema)s=Ok(signal,final)->
 signal=Returned[W 0]/\final=setHeap s(memoClearMemory schema(heap s))/\
 eqb(add(readWord(heap s)(tier0 1)(memoControl schema))(W 2))(W 0)=false/\
 bound(memoControl schema)(words(heap s)(tier0 1))=true/\
 bound(add(memoControl schema)(W 1))(words(heap s)(tier0 1))=true.
Proof.
 intro Run;cbn[memoClearBody step evalC evalE evalArgs evalCmp evalBin bind]in Run.
 destruct(ld64(heap s)(tier0 1)(memoControl schema))as[epoch|error]eqn:Read;cbn[bind]in Run;[|discriminate].
 destruct(eqb(add epoch(W 2))(W 0))eqn:Guard;cbn[step evalE evalArgs evalBin bind]in Run;[discriminate|].
 rewrite Read in Run;cbn[bind]in Run.
 destruct(bound(memoControl schema)(words(heap s)(tier0 1)))eqn:Control;cbn[bind]in Run;[|discriminate].
 cbn[heap setHeap]in Run.
 destruct(bound(add(memoControl schema)(W 1))(words(set64(heap s)(tier0 1)(memoControl schema)(add epoch(W 1)))(tier0 1)))eqn:Next;
 cbn[bind]in Run;[|discriminate].
 injection Run as Signal Final;subst signal final.
 pose proof(front_id_ld64 _ _ _ _ Read)as Epoch;subst epoch.
 split;[reflexivity|split;[reflexivity|split;[exact Guard|split;[reflexivity|]]]].
 unfold bound in Next|-*;rewrite size_set64 in Next;exact Next.
Qed.
End AguaLArenaMemoClearCode.
Print Assumptions AguaLArenaMemoClearCode.memo_clear_body.
