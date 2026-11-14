(** Existence for every dispatch path of the exact numeric payload reader:
    the long-number sentinel, packed loads, and finite scalar fallback. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontReadNatCode
 AguaLFrontReadNatPacked AguaLFrontReadNatPackedComplete AguaLFrontReadNatLoopComplete.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontReadNatCode
 AguaLFrontReadNatPacked AguaLFrontReadNatPackedComplete AguaLFrontReadNatLoopComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontReadNatBodyComplete.
Local Opaque word byte U W add sub evalBin len8 readNatOne readNatTwo readNatLoop.
Lemma read_nat_tail_complete p fuel s:
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 (Z.to_nat(U(locals s 1%nat)-U(locals s 0%nat))<Datatypes.S fuel)%nat ->
 exists q t,step p(exec p fuel)(Seq readNatLoop(Return[Const(W 0)]))s=Ok(q,t).
Proof.
 intros Size Enough;destruct(scalar_loop_complete p(Datatypes.S fuel)s Size Enough)
 as[value[t[Loop[Model Heap]]]].
 change(step p(exec p fuel)readNatLoop s=Ok(Returned[value],t))in Loop.
 cbn[step];rewrite Loop;cbn[bind];eauto.
Qed.
Theorem read_nat_body_complete p fuel s:
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 (Z.to_nat(U(locals s 1%nat)-U(locals s 0%nat))<Datatypes.S fuel)%nat ->
 exists q t,step p(exec p fuel)readNatBody s=Ok(q,t).
Proof.
 intros Size Enough;unfold readNatBody;cbn[step evalC evalE evalCmp evalArgs bind].
 change(evalBin BAdd(locals s 0)(W 18))with(add(locals s 0)(W 18)).
 destruct(U(add(locals s 0)(W 18))<?U(locals s 1))eqn:Long;
 cbn[step evalE evalC evalCmp evalArgs bind setLoc locals heap Nat.eqb];[eauto|].
 change(evalBin BSub(evalBin BSub(locals s 1)(locals s 0))(W 1))with(sub(sub(locals s 1)(locals s 0))(W 1)).
 set(width:=sub(sub(locals s 1)(locals s 0))(W 1)).
 set(ready:=setLoc s 3 width).
 destruct(U(W 8)<=?U(locals s 1))eqn:Eight;cbn[bind].
 - destruct(U(locals s 1)<=?U(len8(heap s)243))eqn:Inside;cbn[bind].
   + destruct(U width<?U(W 8))eqn:One;cbn[bind].
     * assert(Lower:8<=U(locals ready 1))by(change(8<=U(locals s 1));change(8<=?U(locals s 1)=true)in Eight;apply Z.leb_le;exact Eight).
       destruct(read_nat_one_complete p(exec p fuel)ready Lower Size)as[q[t Run]].
       destruct(read_nat_one p(exec p fuel)ready q t Run)as[Signal Heap].
       rewrite Run,Signal;cbn[bind];eauto.
     * cbn[ready setLoc locals Nat.eqb];destruct(U width<?U(W 16))eqn:Small;cbn[bind].
       -- destruct(U(W 16)<=?U(locals s 1))eqn:Sixteen;cbn[bind].
          ++ assert(Lower:16<=U(locals ready 1))by(change(16<=U(locals s 1));change(16<=?U(locals s 1)=true)in Sixteen;apply Z.leb_le;exact Sixteen).
             destruct(read_nat_two_complete p(exec p fuel)ready Lower Size)as[q[t Run]].
             destruct(read_nat_two p(exec p fuel)ready q t Run)as[Signal Heap].
             rewrite Run,Signal;cbn[bind];eauto.
          ++ apply read_nat_tail_complete;assumption.
       -- apply read_nat_tail_complete;assumption.
   + apply read_nat_tail_complete;assumption.
 - apply read_nat_tail_complete;assumption.
Qed.
End AguaLFrontReadNatBodyComplete.
Print Assumptions AguaLFrontReadNatBodyComplete.read_nat_body_complete.
