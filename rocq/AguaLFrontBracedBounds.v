(** Nonzero structural metadata results are genuine bounded endpoints.
    Empty-input, newline and failed-quote returns remain the zero sentinel. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontStrCloseCode AguaLFrontStrCloseValue AguaLFrontStrCloseProgress
 AguaLFrontBracedCode AguaLFrontBracedProgress AguaLFrontBracedLoop AguaLFrontBracedInvocation.
Import ListNotations X64Words AguaL AguaLFrontStrCloseCode AguaLFrontStrCloseValue AguaLFrontStrCloseProgress
 AguaLFrontBracedCode AguaLFrontBracedProgress AguaLFrontBracedLoop AguaLFrontBracedInvocation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBracedBounds.
Local Opaque word byte U W B UB add sub eqb.
Lemma braced_quoted_return s values t:bracedQuotedModel s=(Returned values,t) ->values=[W 0].
Proof.
 unfold bracedQuotedModel;destruct(eqb(strCloseValue(heap s)AguaLFrontStrCloseCode.stringCloseClasses
 (add(locals s 0%nat)(W 1)))(W 0));intro Run;inversion Run;reflexivity.
Qed.
Lemma braced_punctuation_bounds s values t:
 U(locals s 0%nat)<U(len8(heap s)243) ->bracedPunctuationModel s=(Returned values,t) ->
 List.length values=1%nat /\(hd(W 0)values<>W 0 ->U(locals s 0%nat)<U(hd(W 0)values)<=U(len8(heap s)243)).
Proof.
 intro Inside;unfold bracedPunctuationModel.
 destruct(eqb(locals s 2%nat)(W 10));
 [|destruct(eqb(locals s 2%nat)(W 123)||eqb(locals s 2%nat)(W 91));
 [|destruct(eqb(locals s 2%nat)(W 125)||eqb(locals s 2%nat)(W 93));
 [destruct(eqb(locals s 1%nat)(W 0))|]]].
 all:intro Run;inversion Run;subst.
 all:split;[reflexivity|intro Nonzero];try contradiction.
 cbn[hd];rewrite(str_close_add_one _ _ Inside);lia.
Qed.
Lemma braced_body_bounds s values t:
 U(locals s 0%nat)<U(len8(heap s)243) ->bracedBodyModel s=(Returned values,t) ->
 List.length values=1%nat /\(hd(W 0)values<>W 0 ->U(locals s 0%nat)<U(hd(W 0)values)<=U(len8(heap s)243)).
Proof.
 intro Inside;unfold bracedBodyModel;set(c:=W(UB(getD(B 0)(bytes(heap s)243)(U(locals s 0%nat))))).
 destruct(eqb c(W 34)).
 - intro Run;apply braced_quoted_return in Run;subst;split;[reflexivity|contradiction].
 - exact(braced_punctuation_bounds(setLoc s 2 c)values t Inside).
Qed.
Theorem braced_fuel_bounds fuel s q t:bracedFuel fuel s=Some(q,t) ->
 heap t=heap s /\q<>Broke /\List.length(bracedOutput q)=1%nat /\(hd(W 0)(bracedOutput q)<>W 0 ->
 U(locals s 0%nat)<U(hd(W 0)(bracedOutput q))<=U(len8(heap s)243)).
Proof.
 revert s;induction fuel as[|fuel IH];intros s Run;[discriminate|].
 cbn[bracedFuel]in Run;destruct(U(locals s 0%nat)<?U(len8(heap s)243))eqn:Before.
 2:{ inversion Run;subst;repeat split;try reflexivity;try discriminate;contradiction. }
 apply Z.ltb_lt in Before;destruct(bracedBodyModel s)as[r next]eqn:Body.
 destruct(braced_body_progress s r next Before Body)as[Heap[Kind Progress]].
 destruct r.
 - destruct(IH next Run)as[Memory[Signal[Count Bounds]]];split;[congruence|split;[exact Signal|split;[exact Count|]]].
   intro Nonzero;destruct(Progress eq_refl);specialize(Bounds Nonzero);rewrite Heap in Bounds;lia.
 - contradiction.
 - inversion Run;subst;destruct(braced_body_bounds s l t Before Body)as[Count Bounds].
   split;[exact Heap|split;[exact Kind|split;[exact Count|exact Bounds]]].
Qed.
End AguaLFrontBracedBounds.
Print Assumptions AguaLFrontBracedBounds.braced_fuel_bounds.
