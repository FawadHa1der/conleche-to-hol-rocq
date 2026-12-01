(** A parameterized control-cell footprint for constants and tier-bit offsets.
    The checked interval must exclude the protected physical control cell. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads AguaLArenaHandleBitOps AguaLFrontControlIndex.
Import X64Words X64CompilerBin AguaL AguaLBceLoads AguaLArenaHandleBitOps AguaLFrontControlIndex.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLProtectedControlIndex.
Section Protected.
Variable protected:word.
Definition controlCellIndexSafe e:=match e with
 |Const w=>negb(eqb w protected)
 |Binary BAdd(Const base)(Binary BAnd value(Const mask))=>
   eqb mask(W 1)&&((U protected<?U base)||(U base+1<?U protected))&&(U base+1<?wordModulus)
 |_=>false end.
Theorem control_cell_index_safe e s value:controlCellIndexSafe e=true->evalE e s=Ok value->value<>protected.
Proof.
 destruct e as[w|x|op left right|a i|a i|a|a|cmp left right|data i|g|a t i|a t|source i|a t i|a t i high];
 cbn[controlCellIndexSafe];try discriminate.
 - intros Safe Run;cbn[evalE]in Run;injection Run as Same;subst value.
   apply negb_true_iff in Safe;apply eqb_false;exact Safe.
 - destruct op;try discriminate;destruct left;try discriminate;destruct right;try discriminate;
   destruct b;try discriminate;destruct right2;try discriminate.
   intros Safe Run;apply andb_true_iff in Safe as[Pair Upper];apply andb_true_iff in Pair as[Mask Outside].
   apply eqb_spec in Mask;subst w0;apply orb_true_iff in Outside;apply Z.ltb_lt in Upper.
   cbn[evalE bind]in Run;destruct(evalE right1 s)as[bit|error]eqn:Bit;[|discriminate].
   cbn[bind]in Run;injection Run as Same;subst value.
   intro Same;apply(f_equal U)in Same;change(U(add w(evalBin BAnd bit(W 1)))=U protected)in Same.
   rewrite add_unsigned in Same;
   pose proof(control_bit_bound bit)as Bound;pose proof(U_range w);rewrite Z.mod_small in Same by lia;
   destruct Outside as[Below|Above];apply Z.ltb_lt in Below||apply Z.ltb_lt in Above;lia.
Qed.
End Protected.
End AguaLProtectedControlIndex.
Print Assumptions AguaLProtectedControlIndex.control_cell_index_safe.
