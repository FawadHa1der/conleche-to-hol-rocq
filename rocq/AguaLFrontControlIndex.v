(** The actual control writes use constants or a bounded tier-bit offset.
    This syntactic check proves that neither can target scratch flag cell one. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads AguaLArenaHandleBitOps.
Import X64Words X64CompilerBin AguaL AguaLBceLoads AguaLArenaHandleBitOps.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontControlIndex.
Definition controlIndexSafe e:=match e with
 |Const w=>negb(eqb w(W 1))
 |Binary BAdd(Const base)(Binary BAnd value(Const mask))=>
   eqb mask(W 1)&&(2<=?U base)&&(U base+1<?wordModulus)
 |_=>false end.
Lemma control_bit_bound value:0<=U(evalBin BAnd value(W 1))<=1.
Proof.
 change(W 1)with(W(Z.ones 1));rewrite(word_and_ones value 1 ltac:(lia) ltac:(change(0<=1<wordModulus);unfold wordModulus;lia)).
 change(0<=U(W(U value mod 2))<=1).
 pose proof(Z.mod_pos_bound(U value)2 ltac:(lia))as Bound.
 rewrite word_constant_value by(unfold wordModulus;lia);lia.
Qed.
Theorem control_index_safe e s value:controlIndexSafe e=true->evalE e s=Ok value->value<>W 1.
Proof.
 destruct e as[w|x|op left right|a i|a i|a|a|cmp left right|data i|g|a t i|a t|source i|a t i|a t i high];
 cbn[controlIndexSafe];try discriminate.
 - intros Safe Run;cbn[evalE]in Run;injection Run as Same;subst value.
   apply negb_true_iff in Safe;apply eqb_false;exact Safe.
 - destruct op;try discriminate;destruct left;try discriminate;destruct right;try discriminate;
   destruct b;try discriminate;destruct right2;try discriminate.
   intros Safe Run;apply andb_true_iff in Safe as[Pair Upper];apply andb_true_iff in Pair as[Mask Lower].
   apply eqb_spec in Mask;subst w0;apply Z.leb_le in Lower;apply Z.ltb_lt in Upper.
   cbn[evalE bind]in Run;destruct(evalE right1 s)as[bit|error]eqn:Bit;[|discriminate].
   cbn[bind]in Run;injection Run as Same;subst value.
   intro Same;apply(f_equal U)in Same;change(U(add w(evalBin BAnd bit(W 1)))=U(W 1))in Same.
   rewrite add_unsigned in Same;change(U(W 1))with 1 in Same.
   pose proof(control_bit_bound bit)as Bound;rewrite Z.mod_small in Same by lia;lia.
Qed.
End AguaLFrontControlIndex.
Print Assumptions AguaLFrontControlIndex.control_index_safe.
