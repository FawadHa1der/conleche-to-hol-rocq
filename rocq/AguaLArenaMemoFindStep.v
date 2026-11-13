(** One complete actual memo probe iteration follows the finite stamped-key
    model. Successful execution exposes the real checked slot loads. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots
  AguaLFrontIdGet AguaLArenaMemoProbe AguaLArenaMemoFindCode AguaLArenaMemoFindAdvance.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots
  AguaLFrontIdGet AguaLArenaMemoProbe AguaLArenaMemoFindCode AguaLArenaMemoFindAdvance.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoFindStep.
Definition memoProbeAt array s := memoProbe (words (heap s) (tier0 array))
  (locals s 0) (locals s 1) (locals s 3) (locals s 6) (locals s 2) (locals s 4) (locals s 5).
Definition memoIndex s := mul (add (locals s 6) (locals s 4)) (W 4).
Lemma memo_checked_word array s offset value : ld64 (heap s) (tier0 array) (add (memoIndex s) offset)=Ok value ->
  memoProbeWord (words (heap s) (tier0 array)) (locals s 6) (locals s 4) offset=value.
Proof. intro Read;exact (front_id_ld64 (heap s) (tier0 array) (add (memoIndex s) offset) value Read). Qed.
Local Opaque U W add mul eqb getD evalBin memoAdvanceState.
Theorem memo_find_step_model p k array s r final : U (locals s 5)<U (locals s 2) ->
  step p k (memoFindStep array) s=Ok (r,final) -> heap final=heap s /\
  ((exists values,r=Returned values /\ memoProbeAt array s=values /\ values<>[]) \/
   (r=Normal /\ memoProbeAt array s=memoProbeAt array final)).
Proof.
  intros Less Run;unfold memoFindStep in Run;cbn [step evalC evalE evalCmp bind memoFindIndex] in Run.
  change (evalBin BMul (evalBin BAdd (locals s 6) (locals s 4)) (W 4)) with (memoIndex s) in Run.
  destruct (ld64 (heap s) (tier0 array) (memoIndex s)) as [stamp|error] eqn:Read;cbn [bind evalCmp] in Run;[|discriminate].
  assert (Stamp:memoProbeWord (words (heap s) (tier0 array)) (locals s 6) (locals s 4) (W 0)=stamp).
  { apply memo_checked_word;rewrite add_zero;exact Read. }
  destruct (eqb stamp (locals s 3)) eqn:Live;cbn [bind negb] in Run.
  - cbn [memoFindKeys evalC evalE evalCmp bind memoFindIndex] in Run.
    change (evalBin BMul (evalBin BAdd (locals s 6) (locals s 4)) (W 4)) with (memoIndex s) in Run.
    change (evalBin BAdd (memoIndex s) (W 1)) with (add (memoIndex s) (W 1)) in Run.
    destruct (ld64 (heap s) (tier0 array) (add (memoIndex s) (W 1))) as [key1|error] eqn:Read1;
      cbn [bind evalCmp] in Run;[|discriminate].
    pose proof (memo_checked_word array s (W 1) key1 Read1) as Key1.
    destruct (eqb key1 (locals s 0)) eqn:First;cbn [bind] in Run.
    + cbn [evalC evalE evalCmp bind memoFindIndex] in Run.
      change (evalBin BMul (evalBin BAdd (locals s 6) (locals s 4)) (W 4)) with (memoIndex s) in Run.
      change (evalBin BAdd (memoIndex s) (W 2)) with (add (memoIndex s) (W 2)) in Run.
      destruct (ld64 (heap s) (tier0 array) (add (memoIndex s) (W 2))) as [key2|error] eqn:Read2;
        cbn [bind evalCmp] in Run;[|discriminate].
      pose proof (memo_checked_word array s (W 2) key2 Read2) as Key2.
      destruct (eqb key2 (locals s 1)) eqn:Second;cbn [bind] in Run.
      * cbn [step memoFindReturn evalArgs evalE bind] in Run;injection Run as Signal Output;subst r final.
        split;[reflexivity|left; eexists;split;[reflexivity|];split;[|discriminate]].
        unfold memoProbeAt;rewrite memo_probe_equation,(proj2 (Z.ltb_lt _ _) Less),Stamp,Live.
        unfold memoProbeMatch;rewrite Key1,Key2,First,Second;reflexivity.
      * rewrite memo_find_advance in Run;injection Run as Signal Output;subst r final.
        split;[apply memo_advance_heap|right;split;[reflexivity|]].
        unfold memoProbeAt at 1;rewrite memo_probe_equation,(proj2 (Z.ltb_lt _ _) Less),Stamp,Live.
        unfold memoProbeMatch;rewrite Key1,Key2,First,Second;reflexivity.
    + rewrite memo_find_advance in Run;injection Run as Signal Output;subst r final.
      split;[apply memo_advance_heap|right;split;[reflexivity|]].
      unfold memoProbeAt at 1;rewrite memo_probe_equation,(proj2 (Z.ltb_lt _ _) Less),Stamp,Live.
      unfold memoProbeMatch;rewrite Key1,First;reflexivity.
  - cbn [step memoFindReturn evalArgs evalE bind] in Run;injection Run as Signal Output;subst r final.
    split;[reflexivity|left;eexists;split;[reflexivity|];split;[|discriminate]].
    unfold memoProbeAt;rewrite memo_probe_equation,(proj2 (Z.ltb_lt _ _) Less),Stamp,Live;reflexivity.
Qed.
Print Assumptions memo_find_step_model.
End AguaLArenaMemoFindStep.
