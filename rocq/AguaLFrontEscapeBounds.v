(** Every codepoint produced by the actual escape model is within Unicode's
    encoding range, including replacement values and paired surrogates. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandleBitOps AguaLFrontByteIn AguaLFrontHexModel
 AguaLFrontHexBounds AguaLFrontEscapeModel AguaLFrontSurrogateArithmetic.
Import ListNotations X64Words AguaLArenaHandleBitOps AguaLFrontByteIn AguaLFrontHexModel
 AguaLFrontHexBounds AguaLFrontEscapeModel AguaLFrontSurrogateArithmetic.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeBounds.
Local Opaque word U W add eqb.
Lemma escape_surrogate_bound m ending index high :
 U(fst(escapeSurModel m ending index high))<1114112.
Proof.
 unfold escapeSurModel;destruct (_ && _) eqn:Head;[|change(U(W 65533)<1114112);rewrite word_constant_value;unfold wordModulus;lia].
 destruct(frontHex3Model m ending (add index(W 9)))as[low|];
 [destruct(U low <? U(W 3072))|];cbn[fst];
 try (rewrite word_constant_value;unfold wordModulus;lia).
 apply(escape_pair_range high low).
Qed.
Lemma escape_simple_bound c : eqb c (W 34)||(eqb c(W 92)||eqb c(W 47))=true -> U c<1114112.
Proof.
 intro Simple;apply orb_true_iff in Simple;destruct Simple as [H|H];
 [|apply orb_true_iff in H;destruct H as[H|H]];
 apply eqb_spec in H;subst c;rewrite word_constant_value;unfold wordModulus;lia.
Qed.
Theorem escape_one_codepoint m ending index ok cp next :
 escapeOneModel m ending index=[ok;cp;next] -> U cp<1114112.
Proof.
 unfold escapeOneModel;remember (frontByteAt m ending(add index(W 1)))as c.
 destruct (eqb c (W 34)||(eqb c (W 92)||eqb c (W 47))) eqn:Simple.
 - intro Run;injection Run as Flag CP Next;subst cp;eapply escape_simple_bound;exact Simple.
 - destruct(eqb c (W 98)),(eqb c (W 102)),(eqb c (W 110)),(eqb c (W 114)),(eqb c (W 116)),(negb(eqb c (W 117)));
   try (intro Run;injection Run as Flag CP Next;subst cp;rewrite word_constant_value;unfold wordModulus;lia).
   destruct(frontHex4Model m ending (add index(W 2)))as[value|]eqn:Hex.
   + destruct((U value <? U(W 55296))||(U(W 57344)<=?U value))eqn:Ordinary.
     * intro Run;injection Run as Flag CP Next;subst cp;pose proof(front_hex4_range m ending (add index(W 2)) value Hex);lia.
     * destruct(U(W 56320)<=?U value).
       -- intro Run;injection Run as Flag CP Next;subst cp;rewrite word_constant_value;unfold wordModulus;lia.
       -- destruct(escapeSurModel m ending index value)as[paired last]eqn:Pair.
          intro Run;injection Run as Flag CP Next;subst cp.
          pose proof(escape_surrogate_bound m ending index value)as Bound;rewrite Pair in Bound;exact Bound.
   + intro Run;injection Run as Flag CP Next;subst cp;rewrite word_constant_value;unfold wordModulus;lia.
Qed.
Print Assumptions escape_one_codepoint.
End AguaLFrontEscapeBounds.
