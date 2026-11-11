(** Successful checked header setup of the actual cons-find template. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSlots AguaLArenaFindCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaSlots AguaLArenaFindCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaFindHead.
Definition headState s header offset generation :=
  setLoc (setLoc (setLoc (setLoc (setLoc s 2 (add header (W 8))) 9 offset) 8 (add offset (W 2)))
    6 (mul generation (locals s 0))) 3 (home (locals s 1) (add header (W 8))).
Local Opaque U W.
Theorem find_head_success p k sa s r t : step p k (findHead sa) s=Ok (r,t) ->
  exists header offset generation,
    getZ (words (heap s) (tierA sa (locals s 0))) (U (W 0))=Some header /\
    getZ (words (heap s) (tierA sa (locals s 0))) (U (W 1))=Some offset /\
    getZ (words (heap s) (tier0 1)) (U (W 62))=Some generation /\
    r=Normal /\ t=headState s header offset generation.
Proof.
  unfold findHead; cbn [step evalE bind]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tierA sa (locals s 0))) (U (W 0))) as [header|] eqn:Header;
    cbn [bind setLoc heap locals Nat.eqb]; [|discriminate].
  destruct (getZ (words (heap s) (tierA sa (locals s 0))) (U (W 1))) as [offset|] eqn:Offset;
    cbn [bind setLoc heap locals Nat.eqb]; [|discriminate].
  destruct (getZ (words (heap s) (tier0 1)) (U (W 62))) as [generation|] eqn:Generation;
    cbn [bind setLoc heap locals Nat.eqb]; [|discriminate].
  intro Run; injection Run as Signal State; subst r t.
  exists header,offset,generation; repeat split; reflexivity.
Qed.
Print Assumptions find_head_success.
End AguaLArenaFindHead.
