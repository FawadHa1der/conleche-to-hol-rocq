(** Fast.unescape using the pinned Prelude character conversion/encoder and
    full indexed ByteArray.validateUTF8 implementation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanFastEscapeOne ScanFastEscapeRange
  ScanFastUnescape ScanUtf8Encode ScanUtf8Library ScanUtf8List.
Import ListNotations ScanTypes.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanFastLibraryUnescape.
Definition finish(acc:Bytes) : option Bytes := if ScanUtf8Library.validate acc then Some acc else None.
Fixpoint decodeFuel fuel(b:Bytes)j e(acc:Bytes) : option Bytes := match fuel with
  | 0=>None
  | S fuel=>if j<?List.length b then if j<?e then
      let c:=ScanCursor.byteAt b j in
      if negb(c=?92)then
        if j<?j+1 then decodeFuel fuel b(j+1)e(acc++[c])else None
      else match ScanFastEscapeOne.escape b j with
        | Some(cp,next)=>if j<?next then
            decodeFuel fuel b next e(acc++ScanUtf8Encode.singleton(ScanUtf8Encode.charOfNat(Z.to_nat cp)))
          else None
        | None=>None end
    else finish acc else finish acc
  end.
Definition decode(b:Bytes) := decodeFuel(S(List.length b))b 0(List.length b)[].
Theorem encoded_escape b j cp next : ScanFastEscapeOne.escape b j=Some(cp,next) ->
  ScanUtf8Encode.singleton(ScanUtf8Encode.charOfNat(Z.to_nat cp))=Scan.utf8Of(Z.to_nat cp).
Proof.
  intro E;rewrite ScanUtf8Encode.singleton_encode,(ScanUtf8Encode.escape_char b j cp next E);apply ScanUtf8Encode.encode_source.
  pose proof(ScanFastEscapeRange.success b j cp next E);rewrite Z2Nat.id by lia;lia.
Qed.
Theorem finish_refines acc : Forall(fun c=>c<256)acc -> finish acc=ScanFastUnescape.finish acc.
Proof. intro B;unfold finish,ScanFastUnescape.finish;rewrite ScanUtf8Library.validate_source by exact B;reflexivity. Qed.
Lemma byte_bound b j : Forall(fun c=>c<256)b -> j<List.length b -> ScanCursor.byteAt b j<256.
Proof.
  intros B J;pose proof(ScanUtf8List.bytes_skipn j b B)as T;
    rewrite(ScanCursor.suffix_cons b j J)in T;inversion T;assumption.
Qed.
Theorem decodeFuel_refines fuel b j e acc : Forall(fun c=>c<256)b -> Forall(fun c=>c<256)acc ->
  decodeFuel fuel b j e acc=ScanFastUnescape.decodeFuel fuel b j e acc.
Proof.
  revert b j e acc;induction fuel as[|fuel IH];intros b j e acc B A;[reflexivity|].
  cbn [decodeFuel ScanFastUnescape.decodeFuel].
  destruct(j<?List.length b)eqn:J;[|apply finish_refines;exact A].
  destruct(j<?e);[|apply finish_refines;exact A].
  destruct(negb(ScanCursor.byteAt b j=?92)).
  - destruct(j<?j+1);[|reflexivity];apply IH;[exact B|].
    apply Forall_app;split;[exact A|constructor;[apply byte_bound;[exact B|apply Nat.ltb_lt;exact J]|constructor]].
  - destruct(ScanFastEscapeOne.escape b j)as[[cp next]|]eqn:E;[|reflexivity].
    destruct(j<?next);[|reflexivity];rewrite(encoded_escape b j cp next E).
    apply IH;[exact B|];apply Forall_app;split;[exact A|].
    rewrite <-(encoded_escape b j cp next E),ScanUtf8Encode.singleton_encode;apply ScanUtf8Encode.bytes.
Qed.
Theorem refines b : Forall(fun c=>c<256)b -> decode b=ScanFastUnescape.decode b.
Proof. intro B;apply decodeFuel_refines;[exact B|constructor]. Qed.
Theorem source b : Forall(fun c=>c<256)b -> decode b=
  match Scan.unescape b with Some output=>ScanFastUnescape.finish output|None=>None end.
Proof. intro B;rewrite(refines b B);apply ScanFastUnescape.source. Qed.
End ScanFastLibraryUnescape.
Print Assumptions ScanFastLibraryUnescape.source.
