(** Pinned Lean String/Slice.toNat? over actual UTF8 iteration. Interior,
    nonadjacent underscores are accepted by the pinned library; leading,
    trailing and repeated separators are rejected by its state machine. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Scan StringCursorFold.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCliNat.
Definition digit c:=(48<=?c)&&(c<=?57).
Definition validate(state:option bool)c:=match state with
 |None=>None|Some lastWasDigit=>if c=?95 then if lastWasDigit then Some false else None
   else if digit c then Some true else None end.
Definition valid state:=match state with Some true=>true|_=>false end.
Definition accumulate n c:=if c=?95 then n else n*10+(c-48).
Definition toNat chars:=if valid(fold_left validate chars(Some false))then Some(fold_left accumulate chars 0)else None.
Definition bytes input:option(option nat):=match StringCursorFold.fold validate input(Some false)with
 |None=>None|Some state=>if valid state then option_map(@Some nat)(StringCursorFold.fold accumulate input 0)else Some None end.
Theorem decoded input chars:Forall(fun c=>c<256)input->Scan.decodeUTF8 input=Some chars->bytes input=Some(toNat chars).
Proof.
 intros Input Dec;unfold bytes,toNat;rewrite(StringCursorFold.decoded validate input(Some false)chars Input Dec).
 destruct(valid(fold_left validate chars(Some false)));[rewrite(StringCursorFold.decoded accumulate input 0 chars Input Dec)|];reflexivity.
Qed.
Lemma failed chars:fold_left validate chars None=None.
Proof. induction chars;[reflexivity|cbn[fold_left validate];exact IHchars]. Qed.
Theorem leading_separator chars:toNat(95::chars)=None.
Proof. unfold toNat;cbn[fold_left validate];rewrite failed;reflexivity. Qed.
Theorem consecutive_separator before after:toNat(before++95::95::after)=None.
Proof.
 unfold toNat;rewrite fold_left_app;cbn[fold_left];destruct(fold_left validate before(Some false))as[[|]|];
 cbn[validate];rewrite failed;reflexivity.
Qed.
Theorem trailing_separator before:toNat(before++[95])=None.
Proof.
 unfold toNat;rewrite fold_left_app;cbn[fold_left];destruct(fold_left validate before(Some false))as[[|]|];reflexivity.
Qed.
Theorem separator_value:toNat[49;95;48;48;48]=Some 1000.
Proof. reflexivity. Qed.
End SourceCliNat.
Print Assumptions SourceCliNat.decoded.
Print Assumptions SourceCliNat.consecutive_separator.
