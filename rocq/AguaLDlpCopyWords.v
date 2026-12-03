(** Source-only draft. Successful recursive copying writes exactly the low
    32 bits of the initial DLP slice, in order, into the EREC pool. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLDlpCopy.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLDlpCopy.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLDlpCopyWords.
Fixpoint sourceWords m source count:=match count with
| O=>[]
| Datatypes.S k=>mask32(readWord m(tier0 68)source)::sourceWords m(add source(W 1))k
end.
Fixpoint writeWords m destination values:=match values with
| []=>m
| value::rest=>writeWords(set64 m(tier0 136)destination value)(add destination(W 1))rest
end.
Local Opaque U W add sub readWord set64.
Lemma source_frame count m destination value source:
 sourceWords(set64 m(tier0 136)destination value)source count=sourceWords m source count.
Proof.
 idtac "DLP_WORDS source_frame start".
 revert source;induction count as[|count IH];intro source;[reflexivity|].
 idtac "DLP_WORDS source_frame reduction".
 cbn[sourceWords];rewrite read_word_set64_other by discriminate;rewrite IH;reflexivity.
Qed.
Lemma decrement amount:X64Words.eqb amount(W 0)=false->
 Z.to_nat(U amount)=Datatypes.S(Z.to_nat(U(sub amount(W 1)))).
Proof.
 idtac "DLP_WORDS decrement start".
 intro Nonzero;apply eqb_false in Nonzero.
 assert(Positive:0<U amount).
 { pose proof(U_range amount);assert(U amount<>0).
   { intro Zero;apply Nonzero;apply U_injective;rewrite Zero;reflexivity. }
   lia. }
 idtac "DLP_WORDS decrement positivity complete".
 assert(Value:U(sub amount(W 1))=U amount-1).
 { rewrite sub_unsigned;change((U amount-1)mod wordModulus=U amount-1).
   apply Z.mod_small;pose proof(U_range amount);lia. }
 idtac "DLP_WORDS decrement conversion".
 rewrite Value,<-Z2Nat.inj_succ by lia;f_equal;lia.
Qed.
Theorem model_words fuel m destination source amount after:
 copyMemory fuel m destination source amount=Some after->
 after=writeWords m destination(sourceWords m source(Z.to_nat(U amount))).
Proof.
 idtac "DLP_WORDS model_words start".
 revert m destination source amount after;induction fuel as[|fuel IH];intros m destination source amount after Copy;[discriminate|].
 cbn[copyMemory]in Copy;destruct(X64Words.eqb amount(W 0))eqn:Empty.
 - idtac "DLP_WORDS model_words empty".
   apply eqb_spec in Empty;subst amount;injection Copy as Final;subst after;reflexivity.
 - idtac "DLP_WORDS model_words nonempty".
   pose proof(IH _ _ _ _ _ Copy)as Tail.
   assert(Layer:forall(memory:mem)(dst src:word)(count:nat),
    writeWords memory dst(sourceWords memory src(Datatypes.S count))=
    writeWords(set64 memory(tier0 136)dst(mask32(readWord memory(tier0 68)src)))
     (add dst(W 1))(sourceWords memory(add src(W 1))count)).
   { intros memory dst src count;reflexivity. }
   pose proof(source_frame(Z.to_nat(U(sub amount(W 1))))m destination
    (mask32(readWord m(tier0 68)source))(add source(W 1)))as SourceFrame.
   pose proof(f_equal
    (writeWords(set64 m(tier0 136)destination(mask32(readWord m(tier0 68)source)))
     (add destination(W 1)))SourceFrame)as Framed.
   pose proof(f_equal(fun count=>writeWords m destination(sourceWords m source count))
    (decrement amount Empty))as CountStep.
   idtac "DLP_WORDS model_words explicit equality chain".
   exact(eq_trans Tail(eq_trans Framed(eq_sym(eq_trans CountStep
    (Layer m destination source(Z.to_nat(U(sub amount(W 1))))))))).
Qed.
Theorem execution_words p fuel name s destination source amount values final:
 lookup p name=Some(copyFunction name)->
 invoke p(exec p fuel)name[destination;source;amount]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\
 heap final=writeWords(heap s)destination(sourceWords(heap s)source(Z.to_nat(U amount))).
Proof.
 idtac "DLP_WORDS execution_words start".
 intros Lookup Run;destruct(AguaLDlpCopy.execution p fuel name s destination source amount values final Lookup Run)
 as[Values[Locals Copy]].
 split;[exact Values|split;[exact Locals|eapply model_words;exact Copy]].
Qed.
End AguaLDlpCopyWords.
Print Assumptions AguaLDlpCopyWords.execution_words.
