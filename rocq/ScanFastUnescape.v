(** The indexed source decoder, with its accumulator, progress guards and
    final UTF8 validation. Internal fuel is derived from the input size. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanEscapeStep
  ScanFastEscapeOne ScanFastContinuation ScanFastEscapeSource ScanFastEscapeBounds.
Import ListNotations ScanTypes.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanFastUnescape.

Definition finish (acc:Bytes) : option Bytes := if Scan.validUTF8 acc then Some acc else None.
Fixpoint decodeFuel (fuel:nat) (b:Bytes) (j e:nat) (acc:Bytes) : option Bytes :=
  match fuel with
  | 0 => None
  | S fuel =>
    if j <? length b then
      if j <? e then
        let c:=ScanCursor.byteAt b j in
        if negb(c=?92) then
          if j <? j+1 then decodeFuel fuel b (j+1) e (acc++[c]) else None
        else match ScanFastEscapeOne.escape b j with
        | Some(cp,next) => if j <? next then
            decodeFuel fuel b next e (acc++Scan.utf8Of(Z.to_nat cp)) else None
        | None => None
        end
      else finish acc
    else finish acc
  end.
Definition decode (b:Bytes) : option Bytes := decodeFuel (S(length b)) b 0 (length b) [].

Local Opaque Scan.utf8Of Scan.unescape finish.
Theorem decodeFuel_source fuel b j acc : length b-j<fuel ->
  decodeFuel fuel b j (length b) acc =
    match Scan.unescape (skipn j b) with
    | Some output => finish (acc++output)
    | None => None
    end.
Proof.
  revert b j acc; induction fuel as [|fuel IH]; intros b j acc enough; [lia|].
  cbn [decodeFuel]; destruct (j <? length b) eqn:J.
  - apply Nat.ltb_lt in J. rewrite (ScanCursor.suffix_cons b j J).
    destruct (ScanCursor.byteAt b j =?92) eqn:slash; cbn [negb].
    + apply Nat.eqb_eq in slash; rewrite slash.
      destruct (skipn (S j) b) as [|d rest] eqn:tail.
      * rewrite (ScanFastEscapeSource.trailing_slash b j tail); reflexivity.
      * rewrite ScanEscapeStep.unescape_slash.
        pose proof (ScanFastEscapeSource.afterSlash b j d rest tail) as source.
        destruct (ScanFastEscapeOne.escape b j) as [[cp next]|] eqn:escaped.
        -- pose proof (ScanFastEscapeBounds.success b j cp next escaped) as [lo hi].
           assert (advance:(j<?next)=true) by (apply Nat.ltb_lt;lia).
           rewrite advance,IH by lia.
           unfold ScanFastEscapeSource.erase,ScanFastContinuation.readout in source.
           cbn [option_map fst snd] in source; rewrite <-source.
           unfold ScanEscapeStep.resume.
           destruct (Scan.unescape (skipn next b)) as [output|]; [|reflexivity].
           cbn [option_map]; rewrite app_assoc; reflexivity.
        -- unfold ScanFastEscapeSource.erase in source; cbn [option_map] in source.
           rewrite <-source; reflexivity.
    + apply Nat.eqb_neq in slash; rewrite ScanEscapeStep.unescape_raw by exact slash.
      assert (advance:(j<?j+1)=true) by (apply Nat.ltb_lt;lia).
      rewrite advance,IH by lia. replace (j+1) with (S j) by lia.
      destruct (Scan.unescape (skipn (S j) b)) as [output|]; [|reflexivity].
      cbn [option_map]; rewrite <-app_assoc; reflexivity.
  - apply Nat.ltb_ge in J; rewrite ScanCursor.suffix_end by lia.
    change (finish acc=finish(acc++[])); rewrite app_nil_r; reflexivity.
Qed.

Theorem source b : decode b =
  match Scan.unescape b with Some output => finish output | None => None end.
Proof.
  unfold decode; rewrite decodeFuel_source by lia; reflexivity.
Qed.
End ScanFastUnescape.
Print Assumptions ScanFastUnescape.decodeFuel_source.
Print Assumptions ScanFastUnescape.source.
