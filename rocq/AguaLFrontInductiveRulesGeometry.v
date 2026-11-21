(** The original 32-bit rule-count guard makes the eleven-word product exact.
    Allocated ownership then derives every rule and field address without
    wrapping; no source-input numeric restriction is added here. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkBlock
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentRuleVector.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkBlock
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentRuleVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRulesGeometry.
Local Opaque U W add mul.
Theorem rule_count_product count:U count<4294967296->U(mul(W 11)count)=11*U count.
Proof. intro Count;rewrite mul_unsigned;change(U(W 11))with 11;apply Z.mod_small;pose proof(U_range count);unfold wordModulus;lia. Qed.
Theorem rule_index_increment count index:U count<4294967296->U index<U count->
 U(add index(W 1))=U index+1.
Proof. intros Count Index;rewrite add_unsigned;change(U(W 1))with 1;apply Z.mod_small;pose proof(U_range index);unfold wordModulus;lia. Qed.
Theorem rule_subrecord m base count index:
 U count<4294967296->PermanentOwned m base(mul(W 11)count)->U index<U count->
 PermanentOwned m(add base(mul(W 11)index))(W 11)/\
 U(add base(mul(W 11)index))=U base+11*U index/\
 add base(mul(W 11)index)=permanentRuleAddress base(Z.to_nat(U index)).
Proof.
 intros Count Owned Index.
 assert(Offset:U(mul(W 11)index)=11*U index)by(apply rule_count_product;lia).
 assert(Width:U(mul(W 11)count)=11*U count)by(apply rule_count_product;exact Count).
 assert(Bound:U(mul(W 11)index)<U(mul(W 11)count))by(rewrite Offset,Width;lia).
 pose proof(proj1(work_block_address m 68 base(mul(W 11)count)(mul(W 11)index)(proj1 Owned)(proj2 Owned)Bound))as Address.
 split.
 - apply permanent_subblock with(base:=base)(size:=mul(W 11)count);try assumption;rewrite Offset,Width;change(U(W 11))with 11;lia.
 - rewrite Offset in Address;split;[exact Address|].
   unfold permanentRuleAddress;rewrite Z2Nat.id by exact(proj1(U_range index));rewrite <-Address;symmetry;apply W_U.
Qed.
End AguaLFrontInductiveRulesGeometry.
Print Assumptions AguaLFrontInductiveRulesGeometry.rule_subrecord.
