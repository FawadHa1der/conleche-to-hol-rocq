(** Original quoted-natural source value is the actual returned pool slice
    under the complete physical literal reader. Leading zeroes and arbitrarily
    many decimal digits are included; no one-word sentinel exclusion is used. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback AguaLArenaExprPhysical
 AguaLFrontNatMadWords AguaLFrontNatLiteralArithmeticCode AguaLFrontNatLiteralSpan AguaLFrontNatLiteralSpanValue AguaLFrontNatDecCode AguaLFrontNatDecModel AguaLFrontNatDecInvoke AguaLFrontNatDecValue.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback AguaLArenaExprPhysical
 AguaLFrontNatMadWords AguaLFrontNatLiteralArithmeticCode AguaLFrontNatLiteralSpan AguaLFrontNatLiteralSpanValue AguaLFrontNatDecCode AguaLFrontNatDecModel AguaLFrontNatDecInvoke AguaLFrontNatDecValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatDecSource.
Theorem expr_pool_words_equal m offset count:poolWords m offset count=exprPoolWords m offset count.
Proof. unfold poolWords,exprPoolWords;change(W 0)with(W(Z.of_nat 0));rewrite pool_words_sequence;reflexivity. Qed.
Theorem nat_dec_model_source fuel m a b value values final:
 Z.of_nat(List.length(bytes m 243))<wordModulus->PoolOK m->NatLiteralSpan m a b value->
 natDecModel fuel m a b=Some(values,final)->
 exists count,values=[poolTop m;count] /\exprLimbValue(exprPoolWords final(poolTop m)count)=value.
Proof.
 intros Size OK Span Run;destruct(nat_literal_span_value m a b value Size Span)as(first & n & Start & Ending & Bounds & Digits & Value).
 destruct(nat_dec_model_value fuel m a b values final first n OK Start Ending Digits Run)as[count[Values Limbs]].
 exists count;split;[exact Values|apply Nat2Z.inj;rewrite <-expr_pool_words_equal,<-limb_value_z,Limbs;exact Value].
Qed.
Theorem nat_dec_source p name chunkName madName fuel s a b value values final:
 lookup p name=Some(exactNatDec chunkName madName)->lookup p chunkName=Some exactDecChunk->lookup p madName=Some exactNatMad->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->PoolOK(heap s)->NatLiteralSpan(heap s)a b value->
 invoke p(exec p fuel)name[a;b]s=Ok(values,final)->
 locals final=locals s /\exists count,values=[poolTop(heap s);count] /\exprLimbValue(exprPoolWords(heap final)(poolTop(heap s))count)=value.
Proof.
 intros Lookup Chunk Mad Size OK Span Run.
 destruct(nat_dec_invoke p name chunkName madName fuel s a b values final Lookup Chunk Mad Run)as[Locals Model].
 split;[exact Locals|eapply nat_dec_model_source;[exact Size|exact OK|exact Span|exact Model]].
Qed.
End AguaLFrontNatDecSource.
Print Assumptions AguaLFrontNatDecSource.nat_dec_source.
