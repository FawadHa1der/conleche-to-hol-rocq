(** The actual frontend's failure line number cannot wrap to successful
    zero while the line counter is bounded by its physical input cursor. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontRunCode AguaLFrontRunIteration.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontRunCode AguaLFrontRunIteration.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontRunCounterBound.
Local Opaque word byte U W add.
Lemma increment_bounded count cursor limit:
 U count<=U cursor->U cursor<limit->limit<wordModulus->
 U(add count(W 1))=U count+1/\add count(W 1)<>W 0.
Proof.
 intros Count Cursor Limit;assert(Value:U(add count(W 1))=U count+1).
 { rewrite add_unsigned;change(U(W 1))with 1;rewrite Z.mod_small;pose proof(U_range count);lia. }
 split;[exact Value|intro Zero;apply(f_equal U)in Zero;rewrite Value in Zero;change(U(W 0))with 0 in Zero;pose proof(U_range count);lia].
Qed.
Theorem advance_counter middle next:
 U(locals middle 3)<=U(locals middle 0)->U(locals middle 0)<U next->
 U(locals(frontRunAdvanced middle next)3)<=U(locals(frontRunAdvanced middle next)0)/\
 locals(frontRunAdvanced middle next)3<>W 0.
Proof.
 intros Count Advance.
 destruct(increment_bounded(locals middle 3)(locals middle 0)(U next)Count Advance(proj2(U_range next)))as[Value Nonzero].
 unfold frontRunAdvanced,frontRunCounted;cbn[locals setLoc setLocs Nat.eqb hd tl].
 split;[rewrite Value;lia|exact Nonzero].
Qed.
Theorem rejected_iteration p k name s middle:
 invoke p k name[locals s 0]s=Ok([W 0;W 0],middle)->
 step p k(frontRunIteration name)s=
 Ok(Returned[add(locals middle 3)(W 1)],setLoc(setLocs middle[1%nat;2%nat][W 0;W 0])3(add(locals middle 3)(W 1))).
Proof.
 intro Call;unfold frontRunIteration;cbn[step evalArgs evalE bind];rewrite Call.
 cbn[bind step evalC evalE evalCmp evalBin setLocs setLoc locals Nat.eqb hd tl].
 rewrite eqb_refl;reflexivity.
Qed.
End AguaLFrontRunCounterBound.
Print Assumptions AguaLFrontRunCounterBound.increment_bounded.
Print Assumptions AguaLFrontRunCounterBound.advance_counter.
Print Assumptions AguaLFrontRunCounterBound.rejected_iteration.
