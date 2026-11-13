(** Exact header/default-region selection of the memo putter, using its
    own local register assignment and preserving the complete heap. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots
  AguaLArenaMemoLayout AguaLArenaMemoDefault AguaLFrontIdGet AguaLArenaMemoPutCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots
  AguaLArenaMemoLayout AguaLArenaMemoDefault AguaLFrontIdGet AguaLArenaMemoPutCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoPutRegion.
Definition memoPutRegionState schema s :=
  if eqb (readWord (heap s) (tier0 (memoArray schema)) (W 0)) (memoStamp schema (heap s)) then
    setLoc (setLoc s 7 (memoBase schema (heap s))) 8 (memoCount schema (heap s))
  else setLoc (setLoc (setLoc s 7 (W 1)) 8 (evalBin BShr (len64 (heap s) (tier0 (memoArray schema))) (W 2)))
    8 (memoCount schema (heap s)).
Local Opaque U W evalBin add sub mul eqb.
Theorem memo_put_region p k schema s r final : locals s 6=memoStamp schema (heap s) ->
  step p k (memoPutRegion schema) s=Ok(r,final) -> r=Normal /\ final=memoPutRegionState schema s.
Proof.
  intros Stamp Run;unfold memoPutRegion in Run;cbn [step evalC evalE evalCmp bind] in Run.
  destruct (ld64 (heap s) (tier0 (memoArray schema)) (W 0)) as [header|error] eqn:Header;cbn [bind evalCmp] in Run;[|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Header) as HeaderRead.
  unfold memoPutRegionState,memoBase,memoCount;rewrite HeaderRead,<-Stamp.
  destruct (eqb header (locals s 6)) eqn:Live;cbn [bind step evalE] in Run.
  - destruct (ld64 (heap s) (tier0 (memoArray schema)) (W 1)) as [base|error] eqn:Base;cbn [bind heap setLoc] in Run;[|discriminate].
    destruct (ld64 (heap s) (tier0 (memoArray schema)) (W 2)) as [count|error] eqn:Count;cbn [bind] in Run;[|discriminate].
    injection Run as Signal Output;subst r final;split;[reflexivity|].
    rewrite (front_id_ld64 _ _ _ _ Base),(front_id_ld64 _ _ _ _ Count);reflexivity.
  - cbn [step evalC evalE evalCmp bind setLoc heap locals Nat.eqb] in Run.
    change (U (W 16384)) with 16384 in Run.
    destruct (16384<?U (evalBin BShr (len64 (heap s) (tier0 (memoArray schema))) (W 2))) eqn:Cap.
    + cbn [bind step evalE] in Run;injection Run as Signal Output;subst r final;split;[reflexivity|].
      rewrite memo_default_alt;cbn zeta;rewrite Cap;reflexivity.
    + cbn [bind step evalE evalCmp setLoc heap locals Nat.eqb] in Run.
      change (U (W 0)) with 0 in Run.
      destruct (0<?U (evalBin BShr (len64 (heap s) (tier0 (memoArray schema))) (W 2))) eqn:Positive;
        cbn [bind] in Run;injection Run as Signal Output;subst r final;split;try reflexivity;
        rewrite memo_default_alt;cbn zeta;rewrite Cap,Positive;reflexivity.
Qed.
Print Assumptions memo_put_region.
End AguaLArenaMemoPutRegion.
