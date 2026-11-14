(** Modular USize unescaping with the exact pinned pure UTF8 library. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanFastEscapeOne ScanFastEscapeWord
  ScanFastUnescape ScanFastUnescapeWord ScanUtf8Encode ScanFastLibraryUnescape.
Import ListNotations ScanTypes.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanFastLibraryWord.
Fixpoint decodeFuel fuel width(b:Bytes)j e(acc:Bytes) : option Bytes := match fuel with
  | 0=>None
  | S fuel=>if j<?List.length b then if j<?e then
      let c:=ScanCursor.byteAt b j in
      if negb(c=?92)then
        let next:=(j+1)mod width in
        if j<?next then decodeFuel fuel width b next e(acc++[c])else None
      else match ScanFastEscapeWord.escape width b j with
      | Some(cp,next)=>if j<?next then
          decodeFuel fuel width b next e(acc++ScanUtf8Encode.singleton(ScanUtf8Encode.charOfNat(Z.to_nat cp)))else None
      | None=>None end
    else ScanFastLibraryUnescape.finish acc else ScanFastLibraryUnescape.finish acc
  end.
Definition decode width b := decodeFuel(S(List.length b))width b 0(List.length b)[].
Theorem decodeFuel_refines fuel width b j e acc : List.length b<width ->
  decodeFuel fuel width b j e acc=ScanFastLibraryUnescape.decodeFuel fuel b j e acc.
Proof.
  revert j acc;induction fuel as[|fuel IH];intros j acc Size;[reflexivity|].
  cbn [decodeFuel ScanFastLibraryUnescape.decodeFuel].
  destruct(j<?List.length b)eqn:J;[|reflexivity];apply Nat.ltb_lt in J.
  destruct(j<?e);[|reflexivity];destruct(negb(ScanCursor.byteAt b j=?92)).
  - rewrite(Nat.mod_small(j+1)width)by lia;destruct(j<?j+1);[apply IH;exact Size|reflexivity].
  - rewrite ScanFastEscapeWord.refines by assumption.
    destruct(ScanFastEscapeOne.escape b j)as[[cp next]|];[|reflexivity].
    destruct(j<?next);[apply IH;exact Size|reflexivity].
Qed.
Theorem refines width b : List.length b<width -> decode width b=ScanFastLibraryUnescape.decode b.
Proof. apply decodeFuel_refines. Qed.
Theorem pure_refines width b : List.length b<width -> Forall(fun c=>c<256)b ->
  decode width b=ScanFastUnescapeWord.decode width b.
Proof.
  intros Size Bytes;rewrite refines,ScanFastUnescapeWord.refines by exact Size.
  apply ScanFastLibraryUnescape.refines;exact Bytes.
Qed.
Theorem source width b : List.length b<width -> Forall(fun c=>c<256)b -> decode width b=
  match Scan.unescape b with Some output=>ScanFastUnescape.finish output|None=>None end.
Proof. intros Size Bytes;rewrite refines by exact Size;apply ScanFastLibraryUnescape.source;exact Bytes. Qed.
End ScanFastLibraryWord.
Print Assumptions ScanFastLibraryWord.source.
