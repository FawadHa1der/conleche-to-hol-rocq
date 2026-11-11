(** Complete actual two-child metadata reader with exact memory/input
    preservation and the independently defined two-child metadata result. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLMapSource
  AguaLArenaLevelColumnCode AguaLArenaLevelColumnMap AguaLArenaPairColumnCode.
Import X64Words X64CompilerBin AguaL AguaLMapSource
  AguaLArenaLevelColumnCode AguaLArenaLevelColumnMap AguaLArenaPairColumnCode.
Unset Implicit Arguments.
Module AguaLArenaPairColumnRead.
Local Opaque U W evalBin.
Theorem pair_column_read p fuel table s r final :
  step p (exec p fuel) (pairColumnRead table) s=Ok (r,final) ->
  r=Normal /\ heap final=heap s /\ locals final 6=pairHasParam table (heap s) (locals s 1) (locals s 2) /\
  (forall j,(j<6)%nat -> locals final j=locals s j).
Proof.
  unfold pairColumnRead; cbn [step].
  destruct (step p (exec p fuel) (mapS pairColumnLeft (levelColumnRead table)) s) as [[signal mid]|err] eqn:Left;
    cbn [bind]; [|discriminate].
  destruct (mapped_level_column_read p fuel pairColumnLeft table s signal mid pair_column_left_injective Left)
    as [Signal [Memory [Value Frame]]]; subst signal; cbn [step bind].
  destruct (step p (exec p fuel) (mapS pairColumnRight (levelColumnRead table)) mid) as [[signal after]|err] eqn:Right;
    cbn [bind]; [|discriminate].
  destruct (mapped_level_column_read p fuel pairColumnRight table mid signal after pair_column_right_injective Right)
    as [Signal [MemoryR [ValueR FrameR]]]; subst signal; cbn [step evalE bind].
  intro Run; injection Run as Signal Output; subst r final.
  split; [reflexivity|split; [cbn [setLoc heap]; congruence|split]].
  - cbn [setLoc locals Nat.eqb]; unfold pairHasParam.
    rewrite (FrameR 6 ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)).
    change (locals mid 6=levelHasParam table (heap s) (locals s 1)) in Value.
    change (locals after 10=levelHasParam table (heap mid) (locals mid 2)) in ValueR.
    rewrite Value,ValueR,Memory,(Frame 2 ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)); reflexivity.
  - intros j J; cbn [setLoc locals]; assert (Different:Nat.eqb j 6=false) by (apply Nat.eqb_neq; lia); rewrite Different.
    rewrite (FrameR j ltac:(change (j<>10)%nat; lia) ltac:(change (j<>7)%nat; lia)
      ltac:(change (j<>8)%nat; lia) ltac:(change (j<>9)%nat; lia)).
    exact (Frame j ltac:(change (j<>6)%nat; lia) ltac:(change (j<>7)%nat; lia)
      ltac:(change (j<>8)%nat; lia) ltac:(change (j<>9)%nat; lia)).
Qed.
Print Assumptions pair_column_read.
Theorem pair_column_then p fuel table tail s r final :
  step p (exec p fuel) (Seq (pairColumnRead table) tail) s=Ok (r,final) ->
  exists mid,heap mid=heap s /\ locals mid 6=pairHasParam table (heap s) (locals s 1) (locals s 2) /\
    (forall j,(j<6)%nat -> locals mid j=locals s j) /\ step p (exec p fuel) tail mid=Ok (r,final).
Proof.
  cbn [step]; destruct (step p (exec p fuel) (pairColumnRead table) s) as [[signal mid]|err] eqn:Read;
    cbn [bind]; [|discriminate].
  destruct (pair_column_read p fuel table s signal mid Read) as [Signal [Memory [Value Frame]]]; subst signal.
  cbn [bind]; intro Tail; exists mid; exact (conj Memory (conj Value (conj Frame Tail))).
Qed.
Print Assumptions pair_column_then.
End AguaLArenaPairColumnRead.
