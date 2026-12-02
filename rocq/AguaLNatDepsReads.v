(** The actual nat_op_deps input prefix reads consecutive vector cells into
    locals2 onward, preserving the query, vector pointer and heap. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet.
Unset Implicit Arguments.
Module AguaLNatDepsReads.
Fixpoint reads offset amount tail:=match amount with
 |Datatypes.O=>tail
 |Datatypes.S remaining=>Seq(Assign(offset+2)%nat(Ld64 200(Binary BAdd(Var 1)(Const(W(Z.of_nat offset))))))
   (reads(Datatypes.S offset)remaining tail)
 end.
Definition loaded s offset:=setLoc s(offset+2)%nat(readWord(heap s)(tier0 200)(add(locals s 1)(W(Z.of_nat offset)))).
Fixpoint loadedAll s offset amount:=match amount with
 |Datatypes.O=>s
 |Datatypes.S remaining=>loadedAll(loaded s offset)(Datatypes.S offset)remaining
 end.
Local Opaque U W add readWord.
Theorem execution p k amount offset tail s signal final:
 step p k(reads offset amount tail)s=Ok(signal,final)->
 step p k tail(loadedAll s offset amount)=Ok(signal,final).
Proof.
 revert offset s;induction amount as[|amount IH];intros offset s Run;[exact Run|].
 cbn[reads step evalE evalBin bind]in Run.
 destruct(ld64(heap s)(tier0 200)(add(locals s 1)(W(Z.of_nat offset))))as[value|error]eqn:Read;
  cbn[bind]in Run;[|discriminate].
 rewrite <-(front_id_ld64 _ _ _ _ Read)in Run.
 exact(IH(Datatypes.S offset)(loaded s offset)Run).
Qed.
Theorem heap_preserved amount offset s:heap(loadedAll s offset amount)=heap s.
Proof. revert offset s;induction amount;intros offset s;[reflexivity|cbn[loadedAll];rewrite IHamount;reflexivity]. Qed.
Theorem untouched amount offset s slot:
 (slot<offset+2\/offset+amount+2<=slot)%nat->locals(loadedAll s offset amount)slot=locals s slot.
Proof.
 revert offset s;induction amount as[|amount IH];intros offset s Outside;[reflexivity|].
 cbn[loadedAll];rewrite(IH(Datatypes.S offset)(loaded s offset)ltac:(lia)).
 cbn[loaded setLoc locals];rewrite (proj2(Nat.eqb_neq slot(offset+2))ltac:(lia));reflexivity.
Qed.
End AguaLNatDepsReads.
Print Assumptions AguaLNatDepsReads.execution.
Print Assumptions AguaLNatDepsReads.untouched.
