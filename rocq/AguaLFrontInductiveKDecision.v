(** The literal final expected-K test agrees with the source boolean,
    using bounded stored fields and the exact actual zero-equivalence reply. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare X64Words X64CompilerBin AguaL AguaLArenaMemory
 AguaLFrontIdGet AguaLFrontInductiveCtorCheckArithmetic AguaLFrontInductiveRecCheckCode AguaLFrontInductiveKCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
 AguaLFrontIdGet AguaLFrontInductiveCtorCheckArithmetic AguaLFrontInductiveRecCheckCode AguaLFrontInductiveKCode.
Open Scope Z_scope.
Open Scope bool_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveKDecision.
Definition levelZeroAccepted value:=match UniverseCompare.isEquiv value Syntax.LZero with Some true=>true|_=>false end.
Definition expectedKSort fields value:=Nat.eqb fields 0 && levelZeroAccepted value.
Lemma expected_k_natural_zero n:Z.of_nat n<wordModulus->eqb(W(Z.of_nat n))(W 0)=Nat.eqb n 0.
Proof.
 intro Bound;destruct(Nat.eqb n 0)eqn:Zero.
 - apply Nat.eqb_eq in Zero;subst n;apply X64Words.eqb_refl.
 - apply(proj2(eqb_false _ _));intro Same;apply Nat.eqb_neq in Zero;apply Zero.
   apply(natural_words_equal n 0 Bound);[unfold wordModulus;lia|exact Same].
Qed.
Lemma expected_k_level_test reply value:
 (reply=W 2<->UniverseCompare.isEquiv value Syntax.LZero=Some true)->eqb reply(W 2)=levelZeroAccepted value.
Proof.
 intro Exact;unfold levelZeroAccepted.
 destruct(UniverseCompare.isEquiv value Syntax.LZero)as[[|]|]eqn:Compare.
 - rewrite(proj2 Exact eq_refl);apply X64Words.eqb_refl.
 - apply(proj2(eqb_false _ _));intro Same;pose proof(proj1 Exact Same)as Bad;discriminate Bad.
 - apply(proj2(eqb_false _ _));intro Same;pose proof(proj1 Exact Same)as Bad;discriminate Bad.
Qed.
Local Opaque W U eqb ld64.
Theorem expected_k_decision p k s fields value signal final:
 readWord(heap s)(tier0 70)(add(locals s 10)(W 4))=W(Z.of_nat fields)->Z.of_nat fields<wordModulus->
 (locals s 11=W 2<->UniverseCompare.isEquiv value Syntax.LZero=Some true)->
 step p k viKDecision s=Ok(signal,final)->
 final=s/\signal=Returned[recKWord(Some(expectedKSort fields value))].
Proof.
 intros Fields Bound Exact Run;unfold viKDecision in Run.
 cbn[step evalC evalCmp evalE evalBin bind]in Run.
 destruct(ld64(heap s)(tier0 70)(add(locals s 10)(W 4)))as[actual|error]eqn:Read;cbn[bind]in Run;[|discriminate Run].
 pose proof(front_id_ld64 _ _ _ _ Read)as Stored;rewrite Fields in Stored;subst actual.
 rewrite(expected_k_natural_zero fields Bound)in Run.
 pose proof(expected_k_level_test(locals s 11)value Exact)as Test.
 destruct(Nat.eqb fields 0)eqn:Zero;cbn[bind]in Run.
 - rewrite Test in Run;destruct(levelZeroAccepted value)eqn:Accepted.
   + cbn[bind step evalArgs evalE]in Run;injection Run as Signal Final;subst signal final;split;[reflexivity|].
     unfold expectedKSort;rewrite Zero,Accepted;reflexivity.
   + cbn[bind step evalArgs evalE]in Run;injection Run as Signal Final;subst signal final;split;[reflexivity|].
     unfold expectedKSort;rewrite Zero,Accepted;reflexivity.
 - cbn[step evalArgs evalE bind]in Run;injection Run as Signal Final;subst signal final;split;[reflexivity|].
   unfold expectedKSort;rewrite Zero;reflexivity.
Qed.
End AguaLFrontInductiveKDecision.
Print Assumptions AguaLFrontInductiveKDecision.expected_k_decision.
