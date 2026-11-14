(** The source decoder with modular USize cursors and its explicit guards. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanFastEscapeOne ScanFastEscapeWord ScanFastUnescape.
Import ListNotations ScanTypes.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanFastUnescapeWord.
Fixpoint decodeFuel (fuel width:nat) (b:Bytes) (j e:nat) (acc:Bytes) : option Bytes :=
  match fuel with
  | 0 => None
  | S fuel => if j<?length b then if j<?e then
      let c:=ScanCursor.byteAt b j in
      if negb(c=?92)then
        let next:=(j+1)mod width in
        if j<?next then decodeFuel fuel width b next e (acc++[c])else None
      else match ScanFastEscapeWord.escape width b j with
      | Some(cp,next)=>if j<?next then
          decodeFuel fuel width b next e (acc++Scan.utf8Of(Z.to_nat cp))else None
      | None=>None
      end
    else ScanFastUnescape.finish acc else ScanFastUnescape.finish acc
  end.
Definition decode width b:=decodeFuel(S(length b))width b 0(length b)[].
Theorem decodeFuel_refines fuel width b j e acc : length b<width ->
  decodeFuel fuel width b j e acc=ScanFastUnescape.decodeFuel fuel b j e acc.
Proof.
  revert j acc;induction fuel as[|fuel IH];intros j acc size;[reflexivity|].
  cbn[decodeFuel ScanFastUnescape.decodeFuel].
  destruct(j<?length b)eqn:J;[|reflexivity]. apply Nat.ltb_lt in J.
  destruct(j<?e);[|reflexivity]. destruct(negb(ScanCursor.byteAt b j=?92)).
  - rewrite(Nat.mod_small(j+1)width)by lia.
    destruct(j<?j+1);[apply IH;exact size|reflexivity].
  - rewrite ScanFastEscapeWord.refines by assumption.
    destruct(ScanFastEscapeOne.escape b j)as[[cp next]|];[|reflexivity].
    destruct(j<?next);[apply IH;exact size|reflexivity].
Qed.
Theorem refines width b : length b<width -> decode width b=ScanFastUnescape.decode b.
Proof. apply decodeFuel_refines. Qed.
Theorem source width b : length b<width -> decode width b=
  match Scan.unescape b with Some output=>ScanFastUnescape.finish output|None=>None end.
Proof. intro size;rewrite refines by exact size;apply ScanFastUnescape.source. Qed.
End ScanFastUnescapeWord.
Print Assumptions ScanFastUnescapeWord.source.
