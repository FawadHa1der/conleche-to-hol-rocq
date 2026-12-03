(** Source-only draft: CTL destinations in the actual header/guard closure
    are constants or a small constant plus a masked tier bit. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
Import X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecProtectedIndex.
Definition safeIndex e:=match e with
 |Const value=>negb(X64Words.eqb value(W 129))
 |Binary BAdd(Const base)(Binary BAnd _ (Const mask))=>
   X64Words.eqb mask(W 1)&&(U base<?128)
 |_=>false end.
Local Opaque U W add.
Lemma masked_range value:0<=U(evalBin BAnd value(W 1))<2.
Proof.
 cbn[evalBin];change(0<=U(W(Z.land(U value)1))<2).
 assert(Mask:Z.land(U value)1=U value mod 2).
 { change(Z.land(U value)(Z.ones 1)=U value mod 2);rewrite Z.land_ones by lia;reflexivity. }
 rewrite U_W,Mask;pose proof(Z.mod_pos_bound(U value)2 ltac:(lia)).
 rewrite Z.mod_small by(unfold wordModulus;lia);lia.
Qed.
Lemma tier_address base value:U base<128->add base(evalBin BAnd value(W 1))<>W 129.
Proof.
 intros Small Equal;pose proof(masked_range value);pose proof(U_range base).
 apply(f_equal U)in Equal;rewrite add_unsigned in Equal.
 change(U(W 129))with 129 in Equal.
 rewrite Z.mod_small in Equal by(unfold wordModulus;lia);lia.
Qed.
Theorem sound expression state value:safeIndex expression=true->
 evalE expression state=Ok value->value<>W 129.
Proof.
 destruct expression as[constant|local|op left right|a i|a i|a|a|c left right|data i|g|
  a tier i|a tier|source i|a tier i|a tier i high];cbn[safeIndex];try discriminate.
 - intros Safe Run;apply Bool.negb_true_iff in Safe;apply eqb_false in Safe.
   cbn[evalE]in Run;injection Run as Same;subst value;exact Safe.
 - destruct op;try discriminate.
   destruct left as[base|lx|lop ll lr|la li|la li|la|la|lc ll lr|ld li|lg|
    la lt li|la lt|ls li|la lt li|la lt li lh];try discriminate.
   destruct right as[rc|rx|inner argument mask|ra ri|ra ri|ra|ra|rc rl rr|rd ri|rg|
    ra rt ri|ra rt|rs ri|ra rt ri|ra rt ri rh];try discriminate.
   destruct inner;try discriminate.
   destruct mask as[maskValue|mx|mop ml mr|ma mi|ma mi|ma|ma|mc ml mr|md mi|mg|
    ma mt mi|ma mt|ms mi|ma mt mi|ma mt mi mh];try discriminate.
   intro Safe;apply andb_true_iff in Safe as[Mask Small];apply eqb_spec in Mask;subst maskValue.
   apply Z.ltb_lt in Small;cbn[evalE bind].
   destruct(evalE argument state)as[result|error]eqn:Read;cbn[bind];[|discriminate].
   intro Run;injection Run as Same;subst value;exact(tier_address _ result Small).
Qed.
End AguaLErecProtectedIndex.
Print Assumptions AguaLErecProtectedIndex.sound.
