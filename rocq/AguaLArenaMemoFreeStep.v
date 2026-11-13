(** One actual free-slot probe iteration rejects duplicate keys and advances
    exactly the finite stamped probe model used by the finder. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots AguaLFrontIdGet
  AguaLArenaMemoProbe AguaLArenaMemoFreeCode AguaLArenaMemoFreeAdvance.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots AguaLFrontIdGet
  AguaLArenaMemoProbe AguaLArenaMemoFreeCode AguaLArenaMemoFreeAdvance.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoFreeStep.
Definition memoFreeProbeAt array s := memoProbe (words (heap s) (tier0 array))
  (locals s 10) (locals s 11) (locals s 6) (locals s 7) (locals s 8) (locals s 4) (locals s 9).
Definition memoFreeAddress s := mul (add (locals s 7) (locals s 4)) (W 4).
Lemma memo_free_checked_word array s offset value : ld64 (heap s) (tier0 array) (add (memoFreeAddress s) offset)=Ok value ->
  memoProbeWord (words (heap s) (tier0 array)) (locals s 7) (locals s 4) offset=value.
Proof. intro Read;exact (front_id_ld64 (heap s) (tier0 array) (add (memoFreeAddress s) offset) value Read). Qed.
Local Opaque U W add mul eqb getD evalBin memoFreeNext.
Theorem memo_free_step p k array s r final :
  U (locals s 9)<U (locals s 8) ->
  memoProbeWord (words (heap s) (tier0 array)) (locals s 7) (locals s 4) (W 0)=locals s 6 ->
  step p k (memoFreeStep array) s=Ok(r,final) ->
  r=Normal /\ final=memoFreeNext s /\ memoFreeProbeAt array s=memoFreeProbeAt array final.
Proof.
  intros Less Live Run;unfold memoFreeStep in Run;cbn [step memoFreeKeys memoFreeIndex evalC evalE evalCmp bind] in Run.
  change (evalBin BMul (evalBin BAdd (locals s 7) (locals s 4)) (W 4)) with (memoFreeAddress s) in Run.
  change (evalBin BAdd (memoFreeAddress s) (W 1)) with (add (memoFreeAddress s) (W 1)) in Run.
  destruct (ld64 (heap s) (tier0 array) (add (memoFreeAddress s) (W 1))) as [key1|error] eqn:Read1;
    cbn [bind evalCmp] in Run;[|discriminate].
  pose proof (memo_free_checked_word array s (W 1) key1 Read1) as Key1.
  destruct (eqb key1 (locals s 10)) eqn:First;cbn [bind] in Run.
  - cbn [evalC evalE evalCmp bind memoFreeIndex] in Run.
    change (evalBin BMul (evalBin BAdd (locals s 7) (locals s 4)) (W 4)) with (memoFreeAddress s) in Run.
    change (evalBin BAdd (memoFreeAddress s) (W 2)) with (add (memoFreeAddress s) (W 2)) in Run.
    destruct (ld64 (heap s) (tier0 array) (add (memoFreeAddress s) (W 2))) as [key2|error] eqn:Read2;
      cbn [bind evalCmp] in Run;[|discriminate].
    pose proof (memo_free_checked_word array s (W 2) key2 Read2) as Key2.
    destruct (eqb key2 (locals s 11)) eqn:Second;cbn [bind] in Run.
    + cbn [step evalE] in Run;discriminate.
    + rewrite memo_free_advance in Run;injection Run as Signal Output;subst r final;split;[reflexivity|split;[reflexivity|]].
      unfold memoFreeProbeAt at 1;rewrite memo_probe_equation,(proj2 (Z.ltb_lt _ _) Less),Live,X64Words.eqb_refl.
      unfold memoProbeMatch;rewrite Key1,Key2,First,Second;reflexivity.
  - rewrite memo_free_advance in Run;injection Run as Signal Output;subst r final;split;[reflexivity|split;[reflexivity|]].
    unfold memoFreeProbeAt at 1;rewrite memo_probe_equation,(proj2 (Z.ltb_lt _ _) Less),Live,X64Words.eqb_refl.
    unfold memoProbeMatch;rewrite Key1,First;reflexivity.
Qed.
Print Assumptions memo_free_step.
End AguaLArenaMemoFreeStep.
