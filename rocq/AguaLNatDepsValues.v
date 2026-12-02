(** Exact values loaded by the literal dependency-dispatch prefix. These
    equalities connect physical local comparisons to the checked pin vector. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLNatDepsReads.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLNatDepsReads.
Unset Implicit Arguments.
Module AguaLNatDepsValues.
Local Opaque U W add readWord.
Theorem loaded_heap s offset:heap(loaded s offset)=heap s.
Proof. reflexivity. Qed.
Theorem loaded_pointer s offset:locals(loaded s offset)1=locals s 1.
Proof.
 cbn[loaded setLoc locals];rewrite(proj2(Nat.eqb_neq 1(offset+2))ltac:(lia));reflexivity.
Qed.
Theorem loaded_value s offset:
 locals(loaded s offset)(offset+2)=
 readWord(heap s)(tier0 200)(add(locals s 1)(W(Z.of_nat offset))).
Proof. cbn[loaded setLoc locals];rewrite Nat.eqb_refl;reflexivity. Qed.
Theorem read amount offset s position:
 (offset<=position<offset+amount)%nat->
 locals(loadedAll s offset amount)(position+2)=
 readWord(heap s)(tier0 200)(add(locals s 1)(W(Z.of_nat position))).
Proof.
 revert offset s;induction amount as[|amount IH];intros offset s Range;[lia|].
 cbn[loadedAll];destruct(Nat.eq_dec position offset)as[Same|Different].
 - subst position;rewrite(untouched amount(Datatypes.S offset)(loaded s offset)(offset+2)ltac:(lia)).
   apply loaded_value.
 - rewrite(IH(Datatypes.S offset)(loaded s offset)ltac:(lia)).
   rewrite loaded_heap,loaded_pointer;reflexivity.
Qed.
End AguaLNatDepsValues.
Print Assumptions AguaLNatDepsValues.read.
