(** Constructed actual string-skipping branch in skip_braced. A nonzero
    closing quote advances strictly, including escaped-byte traversal. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontStrCloseCode AguaLFrontStrCloseValue
 AguaLFrontStrCloseInvocation AguaLFrontStrCloseBounds AguaLFrontStrCloseProgress AguaLFrontBracedCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontStrCloseCode AguaLFrontStrCloseValue
 AguaLFrontStrCloseInvocation AguaLFrontStrCloseBounds AguaLFrontStrCloseProgress AguaLFrontBracedCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBracedQuoted.
Local Opaque word byte U W eqb add strCloseValue.
Theorem braced_quoted_complete p fuel closeName s:
 lookup p closeName=Some(exactStrClose stringCloseClasses) ->(List.length(bytes(heap s)243)<fuel)%nat ->
 step p(exec p fuel)(bracedQuoted closeName)s=Ok(bracedQuotedModel s).
Proof.
 intros Close Enough;unfold bracedQuoted,bracedQuotedModel;cbn[step evalArgs evalE evalBin bind].
 rewrite(str_close_complete p fuel stringCloseClasses closeName s(add(locals s 0%nat)(W 1))Close
 ltac:(pose proof(str_close_budget(heap s)(add(locals s 0%nat)(W 1)));lia)).
 cbn[bind setLocs hd tl step evalC evalE evalCmp setLoc locals Nat.eqb].
 destruct(eqb(strCloseValue(heap s)stringCloseClasses(add(locals s 0%nat)(W 1)))(W 0));reflexivity.
Qed.
Theorem braced_quoted_progress s q t:
 U(locals s 0%nat)<U(len8(heap s)243) ->bracedQuotedModel s=(q,t) ->
 heap t=heap s /\q<>Broke /\(q=Normal ->U(locals s 0%nat)<U(locals t 0%nat)<=U(len8(heap s)243)).
Proof.
 intros Inside;unfold bracedQuotedModel.
 destruct(eqb(strCloseValue(heap s)stringCloseClasses(add(locals s 0%nat)(W 1)))(W 0))eqn:Zero.
 - intro Run;inversion Run;subst;repeat split;try reflexivity;discriminate.
 - intro Run;inversion Run;subst;split;[reflexivity|split;[discriminate|]].
   intro;cbn[setLoc locals Nat.eqb];apply X64Words.eqb_false in Zero.
   pose proof(str_close_value_bounds(heap s)stringCloseClasses(add(locals s 0%nat)(W 1))Zero)as Bound.
   rewrite(str_close_add_one _ _ Inside)in Bound.
   rewrite(str_close_add_one _ _ (proj2 Bound));lia.
Qed.
End AguaLFrontBracedQuoted.
Print Assumptions AguaLFrontBracedQuoted.braced_quoted_complete.
