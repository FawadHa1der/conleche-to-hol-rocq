(** The actual two guards exclude both possible wrapping epochs; the new
    stamp is strictly larger than every stamp admitted by the old relation. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaSlots AguaLArenaMemoLayout.
Import X64Words AguaLArenaSlots AguaLArenaMemoLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoClearArithmetic.
Local Opaque U W add.
Lemma zero_unsigned_word w:U w=0->w=W 0.
Proof. intro E;apply U_injective;rewrite E;reflexivity. Qed.
Theorem memo_clear_epoch old:
 add old(W 1)<>W 0->add old(W 2)<>W 0->
 U old+2<wordModulus/\U(add old(W 1))=U old+1/\
 U(add(add old(W 1))(W 1))=U old+2/\add(add old(W 1))(W 1)<>W 0.
Proof.
 intros First Second;pose proof(U_range old)as Range.
 assert(NotLast:U old<>wordModulus-1).
 { intro Last;apply First,zero_unsigned_word;rewrite add_unsigned,one_unsigned,Last.
   replace(wordModulus-1+1)with wordModulus by lia;apply Z.mod_same;unfold wordModulus;lia. }
 assert(NotPenultimate:U old<>wordModulus-2).
 { intro Last;apply Second,zero_unsigned_word;rewrite add_unsigned,two_unsigned,Last.
   replace(wordModulus-2+2)with wordModulus by lia;apply Z.mod_same;unfold wordModulus;lia. }
 assert(Bound:U old+2<wordModulus)by lia.
 assert(One:U(add old(W 1))=U old+1)by(rewrite add_unsigned,one_unsigned,Z.mod_small;lia).
 assert(Two:U(add(add old(W 1))(W 1))=U old+2)by(rewrite add_unsigned,One,one_unsigned,Z.mod_small;lia).
 repeat split;try assumption;intro Zero;rewrite Zero,zero_unsigned in Two;lia.
Qed.
End AguaLArenaMemoClearArithmetic.
Print Assumptions AguaLArenaMemoClearArithmetic.memo_clear_epoch.
