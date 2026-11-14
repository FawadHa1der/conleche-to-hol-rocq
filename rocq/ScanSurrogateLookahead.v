(** The fast scanner's Dxxx/hex3 lookahead has exactly the source parser's
    non-consuming replacement fallback and six-byte successful continuation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanEscapeStep ScanFastHexSlice ScanHexContinuation.
Import ListNotations ScanTypes.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanSurrogateLookahead.

Definition look (v:nat) (r:Bytes) : nat*Bytes :=
  let cont := (nth 0 r 0 =?92) && (nth 1 r 0 =?117) &&
      ((nth 2 r 0 =?100) || (nth 2 r 0 =?68)) in
  match (if cont then
      match skipn 3 r with
      | a::b::c::_ => ScanFastHexSlice.listHex3 a b c
      | _ => None
      end else None) with
  | Some w => if w <? 3072 then (65533,r)
      else ((v mod 1024)*1024+(w mod 1024)+65536,skipn 6 r)
  | None => (65533,r)
  end.

Theorem exact v r : look v r = ScanEscapeStep.surrogate v r.
Proof.
  unfold look,ScanEscapeStep.surrogate.
  destruct r as [|x r]; [reflexivity|].
  do 92 (destruct x as [|x]; [reflexivity|]).
  destruct x as [|x]; [|reflexivity].
  destruct r as [|y r]; [reflexivity|].
  do 117 (destruct y as [|y]; [reflexivity|]).
  destruct y as [|y]; [|reflexivity].
  destruct r as [|a [|b [|c [|d rest]]]]; try reflexivity.
  all: cbn [nth skipn Nat.eqb andb].
  all: destruct (Nat.eqb a 100 || Nat.eqb a 68) eqn:D; try reflexivity.
  assert (headD:a=100 \/ a=68).
  { apply orb_true_iff in D; destruct D as [D|D]; apply Nat.eqb_eq in D; auto. }
  rewrite ScanHexContinuation.hex4_D by exact headD.
  destruct (ScanFastHexSlice.listHex3 b c d) as [w|]; [|reflexivity].
  cbn [option_map]. rewrite ScanHexContinuation.continuation_threshold.
  rewrite ScanHexContinuation.continuation_low_bits.
  destruct (w <? 3072) eqn:L; destruct (3072 <=? w) eqn:R; try reflexivity;
    apply Nat.ltb_lt in L || apply Nat.ltb_ge in L;
    apply Nat.leb_le in R || apply Nat.leb_gt in R; lia.
Qed.
End ScanSurrogateLookahead.
Print Assumptions ScanSurrogateLookahead.exact.
