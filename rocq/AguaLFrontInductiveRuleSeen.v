(** Partial and complete interpretation of all three raw rule fields keeps
    the full source RuleRec, including exact natural-number bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory ScanTypes Scan.
Import ListNotations X64Words AguaL AguaLArenaMemory ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleSeen.
Definition ruleValue(record:RuleRec)(index:nat):nat:=match index with
 |O=>ruleCtor record|Datatypes.S O=>ruleNfields record|_=>ruleRhs record end.
Definition ruleSet(record:RuleRec)(index value:nat):RuleRec:=match index with
 |O=>Scan.set_ruleCtor value record|Datatypes.S O=>Scan.set_ruleNfields value record|_=>Scan.set_ruleRhs value record end.
Definition RuleSeen m base seen record:=forall index,(index<3)%nat->Nat.testbit seen index=true->
 readWord m(tier0 71)(add base(W(Z.of_nat index)))=W(Z.of_nat(ruleValue record index))/\
 Z.of_nat(ruleValue record index)<wordModulus.
Definition RuleStored m base record:=forall index,(index<3)%nat->
 readWord m(tier0 71)(add base(W(Z.of_nat index)))=W(Z.of_nat(ruleValue record index))/\
 Z.of_nat(ruleValue record index)<wordModulus.
Theorem rule_seen_empty m base record:RuleSeen m base O record.
Proof. intros[|[|[|index]]]Bound Bit;try lia;discriminate. Qed.
Theorem rule_mask_bit index other:(index<3)%nat->(other<3)%nat->Nat.testbit(2^index)other=Nat.eqb index other.
Proof. intros A B;destruct index as[|[|[|index]]];try lia;destruct other as[|[|[|other]]];try lia;reflexivity. Qed.
Theorem rule_index_word index:(index<3)%nat->U(W(Z.of_nat index))=Z.of_nat index.
Proof. intro Bound;rewrite U_W,Z.mod_small;unfold wordModulus;lia. Qed.
Theorem rule_set_here record index value:(index<3)%nat->ruleValue(ruleSet record index value)index=value.
Proof. intros Bound;destruct index as[|[|[|index]]];try lia;reflexivity. Qed.
Theorem rule_set_other record index value other:(index<3)%nat->(other<3)%nat->index<>other->
 ruleValue(ruleSet record index value)other=ruleValue record other.
Proof.
 intros A B Different;destruct index as[|[|[|index]]];try lia;destruct other as[|[|[|other]]];try lia;reflexivity.
Qed.
Theorem rule_seen_complete m base seen record:
 RuleSeen m base seen record->Nat.land seen 7=7%nat->RuleStored m base record.
Proof.
 intros Seen Complete index Bound;apply Seen;[exact Bound|].
 pose proof(f_equal(fun n=>Nat.testbit n index)Complete)as Bit;cbn beta in Bit;rewrite Nat.land_spec in Bit.
 assert(Mask:Nat.testbit 7 index=true)by(destruct index as[|[|[|index]]];try lia;reflexivity).
 rewrite Mask,Bool.andb_true_r in Bit;exact Bit.
Qed.
End AguaLFrontInductiveRuleSeen.
Print Assumptions AguaLFrontInductiveRuleSeen.rule_seen_complete.
