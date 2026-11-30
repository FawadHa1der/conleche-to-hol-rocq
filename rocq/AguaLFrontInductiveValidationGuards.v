(** Accepted literal rejection guards derive the source duplicate predicate
    and exact constructor count from the physically bounded word counts. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLFrontInductiveCtorCheckArithmetic AguaLFrontInductiveValidationCode.
Import ListNotations X64Words AguaL AguaLFrontInductiveCtorCheckArithmetic AguaLFrontInductiveValidationCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveValidationGuards.
Local Opaque viValidateTail W eqb.
Theorem validation_count p k s count expected signal final:
 locals s 11=W(Z.of_nat count)->locals s 3=W(Z.of_nat expected)->Z.of_nat count<wordModulus->Z.of_nat expected<wordModulus->
 step p k viValidateCount s=Ok(signal,final)->count=expected/\step p k viValidateTail s=Ok(signal,final).
Proof.
 intros Count Expected Bound ExpectedBound Run;cbn[viValidateCount step evalC evalCmp evalE bind]in Run;rewrite Count,Expected in Run.
 destruct(eqb(W(Z.of_nat count))(W(Z.of_nat expected)))eqn:Equal;cbn[bind]in Run;[|discriminate Run].
 split;[apply eqb_spec in Equal;eapply natural_words_equal;eassumption|exact Run].
Qed.
Local Opaque viValidateCount.
Theorem validation_duplicate p k s names signal final:
 locals s 12=(if Syntax.Name_nodup names then W 1 else W 0)->
 step p k viValidateDuplicate s=Ok(signal,final)->Syntax.Name_nodup names=true/\step p k viValidateCount s=Ok(signal,final).
Proof.
 intros Reply Run;cbn[viValidateDuplicate step evalC evalCmp evalE bind]in Run;rewrite Reply in Run.
 destruct(Syntax.Name_nodup names)eqn:Nodup.
 - change(eqb(W 1)(W 0))with false in Run;cbn[bind]in Run;split;[reflexivity|exact Run].
 - rewrite eqb_refl in Run;cbn[bind]in Run;discriminate Run.
Qed.
End AguaLFrontInductiveValidationGuards.
Print Assumptions AguaLFrontInductiveValidationGuards.validation_count.
Print Assumptions AguaLFrontInductiveValidationGuards.validation_duplicate.
