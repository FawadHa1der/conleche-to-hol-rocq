(** Writing one checked limb in a nonwrapping pool slice has exactly the
    expected indexed readback; every different index is unchanged. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress AguaLArenaHandleBitOps AguaLArenaWriteRecord AguaLArenaWriteRecordValue.
Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress AguaLArenaHandleBitOps AguaLArenaWriteRecord AguaLArenaWriteRecordValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatPoolWrite.
Local Opaque U W add poolTier poolIndex poolRead.
Theorem pool_limb_write m offset i j value:
 U(poolIndex offset)+Z.of_nat i<1099511627776->U(poolIndex offset)+Z.of_nat j<1099511627776->
 bound(add(poolIndex offset)(W(Z.of_nat i)))(words m(tierA 0(poolTier offset)))=true->
 poolRead(set64 m(tierA 0(poolTier offset))(add(poolIndex offset)(W(Z.of_nat i)))value)(add offset(W(Z.of_nat j)))=
 if Nat.eqb j i then value else poolRead m(add offset(W(Z.of_nat j))).
Proof.
 intros I J Write.
 assert(IWord:U(W(Z.of_nat i))=Z.of_nat i)by(apply word_constant_value;pose proof(pool_index_bound offset);unfold wordModulus;lia).
 assert(JWord:U(W(Z.of_nat j))=Z.of_nat j)by(apply word_constant_value;pose proof(pool_index_bound offset);unfold wordModulus;lia).
 rewrite !pool_read_resolved by(rewrite JWord;exact J).
 destruct(Nat.eqb j i)eqn:Same.
 - apply Nat.eqb_eq in Same;subst j;apply read_word_here;exact Write.
 - apply Nat.eqb_neq in Same;apply read_word_set64_index.
   intro Equal;apply(f_equal U)in Equal;rewrite !add_unsigned,IWord,JWord,!Z.mod_small in Equal;
   pose proof(pool_index_bound offset);unfold wordModulus;lia.
Qed.
End AguaLFrontNatPoolWrite.
Print Assumptions AguaLFrontNatPoolWrite.pool_limb_write.
