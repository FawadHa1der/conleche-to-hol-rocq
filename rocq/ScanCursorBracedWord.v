(** Actual USize arithmetic in Fast.skipBraced, including its string jump. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorStringEnd ScanCursorStringWord ScanCursorBraced.
Import ListNotations ScanTypes.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanCursorBracedWord.
Fixpoint skipFuel fuel width(b:Bytes)i depth : nat := match fuel with
  | 0=>0
  | S fuel=>if i<?List.length b then
      let c:=ScanCursor.byteAt b i in
      if c=?34 then let e:=ScanCursorStringWord.strClose width b((i+1)mod width)in
        if e=?0 then 0 else if i<?(e+1)mod width then skipFuel fuel width b((e+1)mod width)depth else 0
      else if c=?10 then 0
      else if (c=?123)||(c=?91)then skipFuel fuel width b((i+1)mod width)(depth+1)
      else if (c=?125)||(c=?93)then match depth with
        | 0=>(i+1)mod width|S d=>skipFuel fuel width b((i+1)mod width)d end
      else skipFuel fuel width b((i+1)mod width)depth
    else 0 end.
Definition skipBraced width b i depth:=skipFuel(S(List.length b-i))width b i depth.
Theorem skipFuel_refines fuel width b i depth : List.length b<width ->
  skipFuel fuel width b i depth=ScanCursorBraced.skipFuel fuel b i depth.
Proof.
  revert i depth;induction fuel as[|fuel IH];intros i depth Size;[reflexivity|].
  cbn [skipFuel ScanCursorBraced.skipFuel];destruct(i<?List.length b)eqn:J;[|reflexivity].
  apply Nat.ltb_lt in J;rewrite(Nat.mod_small(i+1)width)by lia.
  destruct(ScanCursor.byteAt b i=?34).
  - rewrite ScanCursorStringWord.strClose_refines by exact Size.
    destruct(ScanCursorStringEnd.strClose b(i+1)=?0)eqn:E;[reflexivity|].
    apply Nat.eqb_neq in E;pose proof(ScanCursorStringEnd.strClose_bounds b(i+1)E).
    rewrite(Nat.mod_small(ScanCursorStringEnd.strClose b(i+1)+1)width)by lia.
    destruct(i<?ScanCursorStringEnd.strClose b(i+1)+1);[apply IH;exact Size|reflexivity].
  - destruct(ScanCursor.byteAt b i=?10);[reflexivity|].
    destruct((ScanCursor.byteAt b i=?123)||(ScanCursor.byteAt b i=?91));[apply IH;exact Size|].
    destruct((ScanCursor.byteAt b i=?125)||(ScanCursor.byteAt b i=?93));[destruct depth|];try reflexivity;apply IH;exact Size.
Qed.
Theorem refines width b i depth : List.length b<width -> skipBraced width b i depth=ScanCursorBraced.skipBraced b i depth.
Proof. apply skipFuel_refines. Qed.
Theorem source width b i depth : List.length b<width -> Scan.naiveSkipBraced(skipn i b)depth=
  let e:=skipBraced width b i depth in if e=?0 then None else Some(skipn e b).
Proof. intro Size;rewrite refines by exact Size;apply ScanCursorBraced.source. Qed.
End ScanCursorBracedWord.
Print Assumptions ScanCursorBracedWord.source.
