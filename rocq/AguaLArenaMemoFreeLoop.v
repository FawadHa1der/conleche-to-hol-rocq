(** The actual growth free-slot loop follows the finite stamped probe.
    Successful execution preserves memory and all locals except cursor/depth. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSlots
  AguaLArenaMemoProbe AguaLArenaMemoFreeCode AguaLArenaMemoFreeAdvance AguaLArenaMemoFreeStep.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaSlots
  AguaLArenaMemoProbe AguaLArenaMemoFreeCode AguaLArenaMemoFreeAdvance AguaLArenaMemoFreeStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoFreeLoop.
Local Opaque U W add mul eqb getD evalBin memoFreeNext.
Theorem memo_free_loop p fuel array s r final :
  exec p fuel (memoFreeLoop array) s=Ok(r,final) ->
  r=Normal /\ heap final=heap s /\
  (forall x,x<>4%nat -> x<>9%nat -> locals final x=locals s x) /\
  memoFreeProbeAt array s=
    if U (locals final 9)<?U (locals final 8)
    then [W 0;add (locals final 7) (locals final 4);locals final 9] else [].
Proof.
  revert s r final;induction fuel as [|fuel IH];intros s r final Run;[discriminate|].
  change (step p (exec p fuel) (memoFreeLoop array) s=Ok(r,final)) in Run.
  unfold memoFreeLoop in Run;cbn [step evalC evalE evalCmp bind] in Run.
  destruct (U (locals s 9)<?U (locals s 8)) eqn:Less;cbn [bind] in Run.
  - cbn [evalC evalE evalCmp bind memoFreeIndex] in Run.
    change (evalBin BMul (evalBin BAdd (locals s 7) (locals s 4)) (W 4)) with (memoFreeAddress s) in Run.
    destruct (ld64 (heap s) (tier0 array) (memoFreeAddress s)) as [stamp|error] eqn:Read;cbn [bind evalCmp] in Run;[|discriminate].
    assert (Stamp:memoProbeWord (words (heap s) (tier0 array)) (locals s 7) (locals s 4) (W 0)=stamp).
    { apply memo_free_checked_word;rewrite add_zero;exact Read. }
    destruct (eqb stamp (locals s 6)) eqn:Live;cbn [bind] in Run.
    + destruct (step p (exec p fuel) (memoFreeStep array) s) as [[signal mid]|error] eqn:Body;cbn [bind] in Run;[|discriminate].
      apply X64Words.eqb_spec in Live.
      destruct (memo_free_step p (exec p fuel) array s signal mid (proj1 (Z.ltb_lt _ _) Less)
        (eq_trans Stamp Live) Body) as [Signal [Mid Model]];subst signal mid.
      change (exec p fuel (memoFreeLoop array) (memoFreeNext s)=Ok(r,final)) in Run.
      destruct (IH (memoFreeNext s) r final Run) as [Signal [Memory [Locals Result]]].
      split;[exact Signal|split;[rewrite Memory;apply memo_free_next_heap|split]].
      * intros x X Y;rewrite (Locals x X Y);apply memo_free_next_other;assumption.
      * rewrite Model;exact Result.
    + injection Run as Signal Output;subst r final;split;[reflexivity|split;[reflexivity|split]].
      * intros;reflexivity.
      * unfold memoFreeProbeAt;rewrite memo_probe_equation,Less,Stamp,Live;reflexivity.
  - injection Run as Signal Output;subst r final;split;[reflexivity|split;[reflexivity|split]].
    + intros;reflexivity.
    + unfold memoFreeProbeAt;rewrite memo_probe_equation,Less;reflexivity.
Qed.
Print Assumptions memo_free_loop.
End AguaLArenaMemoFreeLoop.
