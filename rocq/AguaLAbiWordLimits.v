(** Binary machine lengths and the finite ABI table's natural bounds agree;
    these facts discharge fixed-width guards without stronger resource input. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLAbiLayout AguaLAbiGeometry AguaLAbiBinaryCode.
Import X64Words AguaLAbiLayout AguaLAbiGeometry AguaLAbiBinaryCode.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLAbiWordLimits.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed abiFuelM.
Theorem abi_need_unsigned t : abiTabOk t=true -> U (W (Z.of_nat (abiNeed t)))=Z.of_nat (abiNeed t).
Proof.
  intro Check; destruct (@abi_table_checked t Check) as [_ [_ [Need _]]].
  apply Nat2Z.inj_lt in Need; rewrite Nat2Z.inj_pow in Need.
  rewrite U_W; apply Z.mod_small; split; [lia|exact Need].
Qed.
Theorem abi_fuel_unsigned : U (W (Z.of_nat abiFuelM))=Z.of_nat abiFuelM.
Proof. rewrite abi_fuel_binary,U_W; apply Z.mod_small; unfold wordModulus; lia. Qed.
Theorem abi_fuel_bound : Z.of_nat abiFuelM<halfModulus.
Proof. rewrite abi_fuel_binary; unfold halfModulus; lia. Qed.
Theorem unsigned_nonnegative_signed w : U w<halfModulus -> S w=U w.
Proof. intro Bound; unfold S; now rewrite (proj2 (Z.ltb_lt _ _) Bound). Qed.
Theorem unsigned_nonnegative_signed_iff w : 0<=S w <-> U w<halfModulus.
Proof.
  unfold S; pose proof (U_range w); destruct (U w<?halfModulus) eqn:Small.
  - apply Z.ltb_lt in Small; lia.
  - apply Z.ltb_ge in Small; unfold wordModulus,halfModulus in *; lia.
Qed.
Print Assumptions abi_need_unsigned.
End AguaLAbiWordLimits.
