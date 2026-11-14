(** Finite execution of the actual validating-unescape loop. Its fuel
    covers both remaining bytes and real nested raw-prefix validation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
 AguaLFrontUNextCode AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidTail
 AguaLFrontUnescapeCode AguaLFrontUnescapeContracts AguaLFrontUnescapeIteration AguaLFrontUnescapeIterationComplete
 AguaLFrontSourceUnescapeProgress.
Import ListNotations X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
 AguaLFrontUNextCode AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidTail
 AguaLFrontUnescapeCode AguaLFrontUnescapeContracts AguaLFrontUnescapeIteration AguaLFrontUnescapeIterationComplete
 AguaLFrontSourceUnescapeProgress.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceUnescapeComplete.
Local Opaque word byte U W add sub len8 unescapeIteration unescapeIterationModel.
Theorem unescape_loop_exists p fuel classes validName charName byteName valueName hexName threeName nextName s:
 lookup p validName=Some(exactUtf8Valid classes charName) ->lookup p charName=Some exactUtf8Char ->
 lookup p byteName=Some exactFrontByteIn ->lookup p valueName=Some exactFrontHexValue ->
 lookup p hexName=Some(exactFrontHex4 byteName valueName) ->lookup p threeName=Some(exactFrontHex3 byteName valueName) ->
 lookup p nextName=Some(exactUNext byteName threeName) ->
 U(locals s 2%nat)<=U(locals s 0%nat) ->
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->U(locals s 1%nat)+4<wordModulus ->
 (List.length(bytes(heap s)243)+Z.to_nat(U(locals s 1%nat)-U(locals s 0%nat))+4<fuel)%nat ->
 exists q t,exec p fuel(unescapeLoop validName byteName hexName nextName)s=Ok(q,t).
Proof.
 intros Valid Char Bytes Hex Four Three Next.
 pose proof(utf8_valid_contract p classes validName charName Valid(utf8_char_contract p charName Char))as ValidContract.
 pose proof(u_next_contract p nextName byteName valueName threeName Next Bytes Hex Three)as NextContract.
 revert s;induction fuel as[|fuel IH];intros s Start Bound Room Enough;[lia|].
 destruct fuel as[|[|[|fuel]]];try lia.
 change(exists q t,step p(exec p(Datatypes.S(Datatypes.S(Datatypes.S fuel))))
  (unescapeLoop validName byteName hexName nextName)s=Ok(q,t)).
 unfold unescapeLoop,unescapeGuard;cbn[step evalC evalE evalCmp bind].
 destruct(U(locals s 0%nat)<?U(len8(heap s)243))eqn:Physical;cbn[bind];[|eauto].
 destruct(U(locals s 0%nat)<?U(locals s 1%nat))eqn:Inside;cbn[bind];[|eauto].
 apply Z.ltb_lt in Inside.
 destruct(unescape_iteration_exists p fuel classes validName charName byteName valueName hexName threeName nextName s
  Valid Char Bytes Hex Four Three Next Inside Bound Room ltac:(lia))as[q[t Body]].
 rewrite Body;cbn[bind].
 destruct(unescape_iteration p(Datatypes.S(Datatypes.S(Datatypes.S fuel)))classes validName byteName valueName hexName nextName
  s q t ValidContract Bytes Hex Four NextContract Body)as[result[Model[Heap[End Post]]]].
 destruct result as[|cursor run];[subst q;eauto|].
 destruct Post as[Normal[Index Run]];subst q.
 destruct(unescape_iteration_progress _ _ _ _ _ _ cursor run Start Inside Bound Model)as[Advance[RunBound CursorBound]].
 apply IH;rewrite ?Heap,?End,?Index,?Run;try assumption.
 assert(Current:Z.of_nat(Z.to_nat(U(locals s 1%nat)-U(locals s 0%nat)))=
  U(locals s 1%nat)-U(locals s 0%nat))by(rewrite Z2Nat.id;lia).
 assert(After:Z.of_nat(Z.to_nat(U(locals s 1%nat)-U cursor))=
  U(locals s 1%nat)-U cursor)by(rewrite Z2Nat.id;lia);lia.
Qed.
End AguaLFrontSourceUnescapeComplete.
Print Assumptions AguaLFrontSourceUnescapeComplete.unescape_loop_exists.
