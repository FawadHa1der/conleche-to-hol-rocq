(** The literal preparation prefix reads the actual prelude/declaration counts
    and checks their ordering and the declaration-address arithmetic bound. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLBceLoads AguaLStage AguaLFrontIdGet.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLBceLoads AguaLStage AguaLFrontIdGet.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPreparePreludeHead.
Definition preparePreludeHead tail:=
 Seq(Assign 0(Ld64 1(Const(W 240))))
 (Seq(Assign 1(Ld64 67(Const(W 0))))
 (Seq(Ite(Compare Ult(Var 1)(Var 0))(Stop(Const(W 0)))Skip)
 (Seq(Ite(Compare Ule(Const(W 576460752303423488))(Var 1))(Stop(Const(W 0)))Skip)tail))).
Local Opaque U W readWord.
Theorem prepare_prelude_head p k tail s signal final:
 step p k(preparePreludeHead tail)s=Ok(signal,final)->
 exists preludeCount count,
 ld64(heap s)(tier0 1)(W 240)=Ok preludeCount/\
 ld64(heap s)(tier0 67)(W 0)=Ok count/\
 preludeCount=readWord(heap s)(tier0 1)(W 240)/\count=readWord(heap s)(tier0 67)(W 0)/\
 U preludeCount<=U count/\U count<576460752303423488/\
 step p k tail(setLoc(setLoc s 0 preludeCount)1 count)=Ok(signal,final).
Proof.
 cbn[preparePreludeHead step evalE bind];intro Run.
 destruct(ld64(heap s)(tier0 1)(W 240))as[preludeCount|error]eqn:Prelude;cbn[bind]in Run;[|discriminate].
 change(heap(setLoc s 0 preludeCount))with(heap s)in Run.
 destruct(ld64(heap s)(tier0 67)(W 0))as[count|error]eqn:Count;cbn[bind]in Run;[|discriminate].
 cbn[evalC evalE evalCmp bind locals setLoc Nat.eqb heap]in Run.
 destruct(U count<?U preludeCount)eqn:Order;cbn[step evalE bind]in Run;[discriminate|].
 change(U(W 576460752303423488))with 576460752303423488 in Run.
 cbn[evalC evalE evalCmp bind locals setLoc Nat.eqb heap]in Run.
 destruct(576460752303423488<=?U count)eqn:Bound;cbn[step evalE bind]in Run;[discriminate|].
 apply Z.ltb_ge in Order;apply Z.leb_gt in Bound.
 exists preludeCount,count;split;[reflexivity|split;[reflexivity|split]].
 - symmetry;apply front_id_ld64;exact Prelude.
 - split;[symmetry;apply front_id_ld64;exact Count|exact(conj Order(conj Bound Run))].
Qed.
End AguaLPreparePreludeHead.
Print Assumptions AguaLPreparePreludeHead.prepare_prelude_head.
