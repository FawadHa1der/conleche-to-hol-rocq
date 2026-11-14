(** Exact Fast.skipBraced control: mixed braces/brackets count alike,
    strings are skipped structurally, and a preceding newline rejects. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorStringEnd.
Import ListNotations ScanTypes.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanCursorBraced.
Fixpoint skipFuel fuel(b:Bytes)i depth : nat := match fuel with
  | 0=>0
  | S fuel=>if i<?List.length b then
      let c:=ScanCursor.byteAt b i in
      if c=?34 then let e:=ScanCursorStringEnd.strClose b(i+1)in
        if e=?0 then 0 else if i<?e+1 then skipFuel fuel b(e+1)depth else 0
      else if c=?10 then 0
      else if (c=?123)||(c=?91)then skipFuel fuel b(i+1)(depth+1)
      else if (c=?125)||(c=?93)then match depth with
        | 0=>i+1|S d=>skipFuel fuel b(i+1)d end
      else skipFuel fuel b(i+1)depth
    else 0 end.
Definition skipBraced b i depth := skipFuel(S(List.length b-i))b i depth.
Lemma skipFuel_bounds fuel b i depth : skipFuel fuel b i depth=0 \/
  i<skipFuel fuel b i depth<=List.length b.
Proof.
  revert i depth;induction fuel as[|fuel IH];intros i depth;[left;reflexivity|].
  cbn [skipFuel];destruct(i<?List.length b)eqn:J;[apply Nat.ltb_lt in J|left;reflexivity].
  destruct(ScanCursor.byteAt b i=?34).
  - destruct(ScanCursorStringEnd.strClose b(i+1)=?0);[left;reflexivity|].
    destruct(i<?ScanCursorStringEnd.strClose b(i+1)+1)eqn:P;[apply Nat.ltb_lt in P|left;reflexivity].
    destruct(IH(ScanCursorStringEnd.strClose b(i+1)+1)depth);[left;assumption|right;lia].
  - destruct(ScanCursor.byteAt b i=?10);[left;reflexivity|].
    destruct((ScanCursor.byteAt b i=?123)||(ScanCursor.byteAt b i=?91)).
    + destruct(IH(i+1)(depth+1));[left;assumption|right;lia].
    + destruct((ScanCursor.byteAt b i=?125)||(ScanCursor.byteAt b i=?93)).
      * destruct depth as[|depth];[right;lia|].
        destruct(IH(i+1)depth);[left;assumption|right;lia].
      * destruct(IH(i+1)depth);[left;assumption|right;lia].
Qed.
Theorem bounds b i depth : skipBraced b i depth<>0 -> i<skipBraced b i depth<=List.length b.
Proof. intro H;destruct(skipFuel_bounds(S(List.length b-i))b i depth);[contradiction|assumption]. Qed.
Theorem skipFuel_source fuel b i depth : List.length b-i<fuel ->
  Scan.naiveSkipBraced(skipn i b)depth=
    let e:=skipFuel fuel b i depth in if e=?0 then None else Some(skipn e b).
Proof.
  revert i depth;induction fuel as[|fuel IH];intros i depth Enough;[lia|].
  cbn [skipFuel];unfold Scan.naiveSkipBraced at 1;rewrite Scan.run_unfold.
  destruct(i<?List.length b)eqn:Inside.
  - apply Nat.ltb_lt in Inside;rewrite(ScanCursor.suffix_cons b i Inside).
    cbn [Scan.skipBracedStep];replace(S i)with(i+1)by lia.
    destruct(ScanCursor.byteAt b i=?34)eqn:Quote.
    + rewrite(ScanCursorStringEnd.strClose_exact b(i+1)ltac:(lia));cbn zeta.
      destruct(ScanCursorStringEnd.strClose b(i+1)=?0)eqn:End;[reflexivity|].
      apply Nat.eqb_neq in End;pose proof(ScanCursorStringEnd.strClose_bounds b(i+1)End)as[Lo Hi].
      assert(Advance:(i<?ScanCursorStringEnd.strClose b(i+1)+1)=true)by(apply Nat.ltb_lt;lia).
      assert(Progress:(List.length(skipn(S(ScanCursorStringEnd.strClose b(i+1)))b)<?
        List.length(ScanCursor.byteAt b i::skipn(i+1)b))=true).
      {apply Nat.ltb_lt;cbn [List.length];rewrite !length_skipn;lia. }
      rewrite Advance,Progress;replace(S(ScanCursorStringEnd.strClose b(i+1)))
        with(ScanCursorStringEnd.strClose b(i+1)+1)by lia.
      apply IH;lia.
    + destruct(ScanCursor.byteAt b i=?10);[reflexivity|].
      assert(Progress:(List.length(skipn(i+1)b)<?List.length(ScanCursor.byteAt b i::skipn(i+1)b))=true)
        by(apply Nat.ltb_lt;cbn [List.length];lia).
      destruct((ScanCursor.byteAt b i=?123)||(ScanCursor.byteAt b i=?91)).
      * rewrite Progress;replace(depth+1)with(S depth)by lia;apply IH;lia.
      * destruct((ScanCursor.byteAt b i=?125)||(ScanCursor.byteAt b i=?93)).
        -- destruct depth as[|depth].
           ++ assert(End:(i+1=?0)=false)by(apply Nat.eqb_neq;lia);rewrite End;reflexivity.
           ++ rewrite Progress;apply IH;lia.
        -- rewrite Progress;apply IH;lia.
  - apply Nat.ltb_ge in Inside;rewrite ScanCursor.suffix_end by exact Inside;reflexivity.
Qed.
Theorem source b i depth : Scan.naiveSkipBraced(skipn i b)depth=
  let e:=skipBraced b i depth in if e=?0 then None else Some(skipn e b).
Proof. apply skipFuel_source;lia. Qed.
End ScanCursorBraced.
Print Assumptions ScanCursorBraced.source.
