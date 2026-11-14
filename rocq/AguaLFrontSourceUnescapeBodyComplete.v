(** The actual unescape entry initializes its raw-run cursor, executes
    the finite loop, and constructs the final UTF-8 validation call. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
 AguaLFrontUNextCode AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidTail
 AguaLFrontUtf8ValidValue AguaLFrontUtf8ValidInvocation AguaLFrontUnescapeCode AguaLFrontUnescapeContracts
 AguaLFrontUnescapeLoop AguaLFrontSourceUnescapeComplete.
Import ListNotations X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
 AguaLFrontUNextCode AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidTail
 AguaLFrontUtf8ValidValue AguaLFrontUtf8ValidInvocation AguaLFrontUnescapeCode AguaLFrontUnescapeContracts
 AguaLFrontUnescapeLoop AguaLFrontSourceUnescapeComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceUnescapeBodyComplete.
Local Opaque word byte U W unescapeLoop utf8ValidValue.
Theorem unescape_body_exists p fuel classes validName charName byteName valueName hexName threeName nextName s:
 lookup p validName=Some(exactUtf8Valid classes charName) ->lookup p charName=Some exactUtf8Char ->
 lookup p byteName=Some exactFrontByteIn ->lookup p valueName=Some exactFrontHexValue ->
 lookup p hexName=Some(exactFrontHex4 byteName valueName) ->lookup p threeName=Some(exactFrontHex3 byteName valueName) ->
 lookup p nextName=Some(exactUNext byteName threeName) ->
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->U(locals s 1%nat)+4<wordModulus ->
 (List.length(bytes(heap s)243)+Z.to_nat(U(locals s 1%nat)-U(locals s 0%nat))+4<Datatypes.S fuel)%nat ->
 exists q t,step p(exec p fuel)(unescapeBody validName byteName hexName nextName)s=Ok(q,t).
Proof.
 intros Valid Char Bytes Hex Four Three Next Bound Room Enough.
 pose proof(utf8_valid_contract p classes validName charName Valid(utf8_char_contract p charName Char))as ValidContract.
 pose proof(u_next_contract p nextName byteName valueName threeName Next Bytes Hex Three)as NextContract.
 destruct(unescape_loop_exists p(Datatypes.S fuel)classes validName charName byteName valueName hexName threeName nextName
  (setLoc s 2(locals s 0%nat))Valid Char Bytes Hex Four Three Next ltac:(cbn[setLoc locals Nat.eqb];lia)
  Bound Room Enough)as[q[t Loop]].
 destruct(unescape_loop p classes validName byteName valueName hexName nextName ValidContract Bytes Hex Four NextContract
  (Datatypes.S fuel)(setLoc s 2(locals s 0%nat))q t Loop)as[result[Model[Heap[End Post]]]].
 cbn[setLoc locals heap Nat.eqb]in Heap,End.
 unfold unescapeBody;cbn[step evalE bind].
 change(step p(exec p fuel)(unescapeLoop validName byteName hexName nextName)(setLoc s 2(locals s 0%nat))=Ok(q,t))in Loop.
 rewrite Loop;cbn[bind];destruct result as[|index start].
 - subst q;eauto.
 - destruct Post as[Normal[Index Start]];subst q;cbn[step evalArgs evalE bind].
   assert(LastBound:U(locals t 1%nat)<=Z.of_nat(List.length(bytes(heap t)243)))by(rewrite End,Heap;exact Bound).
   assert(LastRoom:U(locals t 1%nat)+4<wordModulus)by(rewrite End;exact Room).
   pose proof(utf8_valid_budget(heap t)(locals t 2%nat)(locals t 1%nat)LastBound)as Budget.
   rewrite(utf8_valid_complete p fuel classes validName charName t(locals t 2%nat)(locals t 1%nat)
    Valid Char LastBound LastRoom ltac:(rewrite Heap in Budget;lia)).
   cbn[bind step evalArgs evalE setLocs setLoc locals heap Nat.eqb hd tl];eauto.
Qed.
End AguaLFrontSourceUnescapeBodyComplete.
Print Assumptions AguaLFrontSourceUnescapeBodyComplete.unescape_body_exists.
