(** A successful complete source string token exposes exactly the body
    consumed by str_put_esc, whether or not that body contains escapes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Scan ScanEscapeStep ScanCursorResult ScanCursorStringEnd ScanCursorEscape ScanFastString ScanFastUnescape.
Import ListNotations.
Unset Implicit Arguments.
Module AguaLFrontSourceStringBody.
Lemma unescape_no_slash input : existsb(Nat.eqb 92)input=false -> Scan.unescape input=Some input.
Proof.
  induction input as[|c rest IH];[reflexivity|];cbn[existsb];intro Absent;apply orb_false_iff in Absent;
    destruct Absent as[Head Tail];apply Nat.eqb_neq in Head.
  rewrite ScanEscapeStep.unescape_raw by congruence;rewrite IH by exact Tail;reflexivity.
Qed.
Theorem source_string_body input index output next :
  ScanFastString.scanString input index=ScanCursorResult.Success output next ->
  exists ending,next=ending+1 /\ index+1<=ending /\ ending<List.length input /\
    Scan.unescape(firstn(ending-(index+1))(skipn(index+1)input))=Some output /\
    Scan.validUTF8 output=true.
Proof.
  unfold ScanFastString.scanString;destruct(negb _);[discriminate|].
  remember(ScanCursorStringEnd.strClose input(index+1))as ending eqn:Close.
  destruct(ending=?0)eqn:Zero;[discriminate|];apply Nat.eqb_neq in Zero.
  assert(Bounds:index+1<=ending /\ ending<List.length input).
  { rewrite Close;apply ScanCursorStringEnd.strClose_bounds;rewrite <-Close;exact Zero. }
  destruct(ScanCursorEscape.hasEscape input(index+1)ending)eqn:Escape.
  - rewrite ScanFastUnescape.source;destruct(Scan.unescape(firstn(ending-(index+1))(skipn(index+1)input)))as[value|]eqn:Decoded;
      [|discriminate].
    unfold ScanFastUnescape.finish;destruct(Scan.validUTF8 value)eqn:Valid;[|discriminate].
    intro Run;injection Run as Output Next;subst output next;exists ending;repeat split;tauto.
  - unfold ScanFastUnescape.finish;destruct(Scan.validUTF8(firstn(ending-(index+1))(skipn(index+1)input)))eqn:Valid;[|discriminate].
    intro Run;injection Run as Output Next;subst output next;exists ending;repeat split;try tauto.
    apply unescape_no_slash;rewrite <-ScanCursorEscape.hasEscape_slice;exact Escape.
Qed.
Print Assumptions source_string_body.
End AguaLFrontSourceStringBody.
