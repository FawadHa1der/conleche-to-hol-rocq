(** Reverse lookup chooses the greatest matching physical vector index. Its
    word subtraction is connected to exact natural indices before the source
    constructor-ordering proof uses the selected position. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveFindLastCode.
Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveFindLastCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveFindLastIndex.
Fixpoint lastIndex m base target count:=match count with
 |O=>None
 |Datatypes.S previous=>if eqb(readWord m(tier0 71)(add base(W(Z.of_nat previous))))target
   then Some previous else lastIndex m base target previous end.
Definition Reply answer flag index:=match answer with
 |None=>flag=W 0/\index=W 0
 |Some chosen=>flag=W 1/\index=W(Z.of_nat chosen)end.
Lemma previous_word n:Z.of_nat(Datatypes.S n)<wordModulus->sub(W(Z.of_nat(Datatypes.S n)))(W 1)=W(Z.of_nat n).
Proof.
 intro Bound;unfold sub;rewrite U_W,Z.mod_small by lia;change(U(W 1))with 1;
 rewrite Nat2Z.inj_succ;f_equal;lia.
Qed.
Lemma previous_address base n:Z.of_nat(Datatypes.S n)<wordModulus->
 sub(add base(W(Z.of_nat(Datatypes.S n))))(W 1)=add base(W(Z.of_nat n)).
Proof.
 intro Bound.
 assert(Next:U(W(Z.of_nat(Datatypes.S n)))=Z.of_nat(Datatypes.S n))by(rewrite U_W,Z.mod_small;lia).
 assert(Previous:U(W(Z.of_nat n))=Z.of_nat n)by(rewrite U_W,Z.mod_small;lia).
 apply U_injective;rewrite sub_unsigned,!add_unsigned,Next,Previous;
 change(U(W 1))with 1;rewrite Zminus_mod_idemp_l by discriminate;f_equal;rewrite Nat2Z.inj_succ;lia.
Qed.
Theorem natural m base target count flag index:FindLast m base target count flag index->
 forall n,count=W(Z.of_nat n)->Z.of_nat n<wordModulus->Reply(lastIndex m base target n)flag index.
Proof.
 intro Search;induction Search as[count Zero|count Nonzero Match|count flag index Nonzero Miss Before IH];intros n Count Bound.
 - apply eqb_spec in Zero;rewrite Count in Zero;apply(f_equal U)in Zero;rewrite U_W,Z.mod_small in Zero by lia.
   change(U(W 0))with 0 in Zero;assert(n=0%nat)by lia;subst n;split;reflexivity.
 - destruct n as[|n];[rewrite Count,X64Words.eqb_refl in Nonzero;discriminate|].
   rewrite Count,previous_address in Match by exact Bound;cbn[lastIndex];rewrite Match.
   split;[reflexivity|rewrite Count;apply previous_word;exact Bound].
 - destruct n as[|n];[rewrite Count,X64Words.eqb_refl in Nonzero;discriminate|].
   rewrite Count,previous_address in Miss by exact Bound;cbn[lastIndex];rewrite Miss.
   apply IH;[rewrite Count;apply previous_word;exact Bound|rewrite Nat2Z.inj_succ in Bound;lia].
Qed.
Definition Last m base target count answer:=match answer with
 |None=>forall index,(index<count)%nat->readWord m(tier0 71)(add base(W(Z.of_nat index)))<>target
 |Some index=>(index<count)%nat/\readWord m(tier0 71)(add base(W(Z.of_nat index)))=target/\
   forall later,(index<later<count)%nat->readWord m(tier0 71)(add base(W(Z.of_nat later)))<>target end.
Theorem greatest m base target count:Last m base target count(lastIndex m base target count).
Proof.
 induction count as[|count IH];[intros index Impossible;lia|].
 cbn[lastIndex];destruct(eqb(readWord m(tier0 71)(add base(W(Z.of_nat count))))target)eqn:Current.
 - apply eqb_spec in Current;split;[lia|split;[exact Current|intros later Impossible;lia]].
 - apply eqb_false in Current;destruct(lastIndex m base target count)as[index|]eqn:Previous;cbn[Last]in IH|-*.
   + destruct IH as[Bound[Value Maximal]];split;[lia|split;[exact Value|]].
     intros later Range;destruct(Nat.eq_dec later count)as[->|Different];[exact Current|apply Maximal;lia].
   + intros index Bound;destruct(Nat.eq_dec index count)as[->|Different];[exact Current|apply IH;lia].
Qed.
End AguaLFrontInductiveFindLastIndex.
Print Assumptions AguaLFrontInductiveFindLastIndex.natural.
Print Assumptions AguaLFrontInductiveFindLastIndex.greatest.
