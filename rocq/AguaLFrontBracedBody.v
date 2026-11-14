(** Every reached skip_braced body executes; physical reads occur only
    under the loop's bound guard. The exact mixed-bracket model is retained. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontStrCloseCode AguaLFrontBracedCode AguaLFrontBracedPunctuation AguaLFrontBracedQuoted.
Import ListNotations X64Words AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontStrCloseCode AguaLFrontBracedCode AguaLFrontBracedPunctuation AguaLFrontBracedQuoted.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBracedBody.
Local Opaque word byte U W B UB eqb add bracedPunctuationModel bracedQuotedModel.
Theorem braced_body_complete p fuel closeName s:
 lookup p closeName=Some(exactStrClose stringCloseClasses) ->
 U(locals s 0%nat)<U(len8(heap s)243) ->(List.length(bytes(heap s)243)<fuel)%nat ->
 step p(exec p fuel)(bracedBody closeName)s=Ok(bracedBodyModel s).
Proof.
 intros Close Inside Enough;unfold bracedBody,bracedBodyModel;cbn[step evalE bind].
 pose proof(len8_no_larger(heap s)243);pose proof(U_range(locals s 0%nat)).
 destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(locals s 0%nat))ltac:(lia))as[c At].
 unfold ld8,mapResult,checked,getD;rewrite At;cbn[bind step evalC evalE evalCmp setLoc locals Nat.eqb].
 destruct(eqb(W(UB c))(W 34));cbn[bind].
 - apply braced_quoted_complete;assumption.
 - apply braced_punctuation_complete.
Qed.
End AguaLFrontBracedBody.
Print Assumptions AguaLFrontBracedBody.braced_body_complete.
