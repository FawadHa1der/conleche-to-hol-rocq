(** Exact indexed escape detection over the source half-open body slice. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanCursorEscape.
Fixpoint hasFuel(fuel:nat)(b:Bytes)(j e:nat):bool:=
  match fuel with
  |0=>false
  |S fuel=>if j<?length b then if j<?e then
      if ScanCursor.byteAt b j=?92 then true else hasFuel fuel b(S j)e
    else false else false
  end.
Definition hasEscape(b:Bytes)(j e:nat):bool:=hasFuel(length b-j)b j e.
Lemma hasFuel_slice:forall fuel b j e,length b-j<=fuel->hasFuel fuel b j e=
  existsb(Nat.eqb 92)(firstn(e-j)(skipn j b)).
Proof.
  induction fuel as[|fuel ih];intros b j e enough.
  - cbn[hasFuel];rewrite ScanCursor.suffix_end by lia;rewrite firstn_nil;reflexivity.
  - cbn[hasFuel];destruct(j<?length b)eqn:jb.
    + apply Nat.ltb_lt in jb;destruct(j<?e)eqn:je.
      * apply Nat.ltb_lt in je;rewrite(ScanCursor.suffix_cons b j jb).
        replace(e-j)with(S(e-S j))by lia;cbn[firstn existsb].
        rewrite(Nat.eqb_sym 92(ScanCursor.byteAt b j));destruct(ScanCursor.byteAt b j=?92);
          [reflexivity|cbn[orb];apply ih;lia].
      * apply Nat.ltb_ge in je;replace(e-j)with 0 by lia;reflexivity.
    + apply Nat.ltb_ge in jb;rewrite(ScanCursor.suffix_end b j jb),firstn_nil;reflexivity.
Qed.
Theorem hasEscape_slice:forall b j e,hasEscape b j e=existsb(Nat.eqb 92)(firstn(e-j)(skipn j b)).
Proof. intros;apply hasFuel_slice;lia. Qed.
Theorem hasEscape_none:forall b j e,hasEscape b j e=false<->~In 92(firstn(e-j)(skipn j b)).
Proof.
  intros b j e;rewrite hasEscape_slice;split.
  - intros absent inside;assert(found:existsb(Nat.eqb 92)(firstn(e-j)(skipn j b))=true).
    { apply existsb_exists;exists 92;split;[exact inside|reflexivity]. }
    congruence.
  - intros absent;destruct(existsb(Nat.eqb 92)(firstn(e-j)(skipn j b)))eqn:found;[|reflexivity].
    apply existsb_exists in found as[x[inside eq]];apply Nat.eqb_eq in eq;subst x;contradiction.
Qed.
End ScanCursorEscape.
Print Assumptions ScanCursorEscape.hasEscape_slice.
Print Assumptions ScanCursorEscape.hasEscape_none.
