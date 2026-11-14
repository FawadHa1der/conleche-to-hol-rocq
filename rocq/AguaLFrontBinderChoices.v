(** All four real match_word calls in scan_binder_info, in source order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontMatchCode AguaLFrontMatchTotal AguaLFrontBinderCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontMatchCode AguaLFrontMatchTotal AguaLFrontBinderCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBinderChoices.
Local Opaque word byte U W B UB add eqb matchValue.
Theorem binder_tries p fuel name cases s q t :lookup p name=Some(exactMatch wordLiteralBytes) ->
 step p(exec p fuel)(binderTries name cases)s=Ok(q,t) ->
 q=Returned[binderChoice(heap s)(locals s 0%nat)cases] /\ heap t=heap s.
Proof.
 intro Lookup;revert s q t;induction cases as[|[[offset count]delta]cases IH];intros s q t Run.
 - cbn[binderTries step evalArgs evalE bind]in Run;inversion Run;subst;split;reflexivity.
 - cbn[binderTries step evalArgs evalE evalBin bind]in Run.
   destruct(invoke p(exec p fuel)name[add(locals s 0%nat)(W 1);W offset;W count]s)as[[values after]|error]eqn:Call;
   cbn[bind]in Run;[|discriminate].
   destruct(match_result p fuel name wordLiteralBytes s(add(locals s 0%nat)(W 1))(W offset)(W count)
    values after Lookup Call)as[Values Same];subst values after.
   cbn[step evalC evalCmp evalArgs evalE evalBin bind setLocs setLoc locals heap Nat.eqb hd tl]in Run.
   cbn[binderChoice];destruct(negb(eqb(matchValue(heap s)wordLiteralBytes(add(locals s 0%nat)(W 1))(W offset)(W count)(W 0))(W 0)));
   cbn[step evalArgs evalE evalBin bind setLoc locals Nat.eqb]in Run.
   + inversion Run;subst;split;reflexivity.
   + destruct(IH _ _ _ Run)as[Signal Heap];exact(conj Signal Heap).
Qed.
End AguaLFrontBinderChoices.
Print Assumptions AguaLFrontBinderChoices.binder_tries.
