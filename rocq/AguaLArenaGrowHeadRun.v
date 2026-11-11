(** Successful checked setup exposes the actual room check and header store. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaGrowHeadCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaGrowHeadCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowHeadRun.
Local Opaque U W.
Theorem grow_head1_success p k sa s r t : step p k (growHead1 sa) s=Ok (r,t) ->
  exists header offset,
    getZ (words (heap s) (tierA sa (locals s 0))) (U (W 0))=Some header /\
    getZ (words (heap s) (tierA sa (locals s 0))) (U (W 1))=Some offset /\
    r=Normal /\ t=growHead1State sa s header offset.
Proof.
  unfold growHead1; cbn [step evalE bind]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tierA sa (locals s 0))) (U (W 0))) as [header|] eqn:H;
    cbn [bind setLoc heap locals Nat.eqb]; [|discriminate].
  destruct (getZ (words (heap s) (tierA sa (locals s 0))) (U (W 1))) as [offset|] eqn:O;
    cbn [bind setLoc heap locals Nat.eqb]; [|discriminate].
  intro Run; injection Run as Signal State; subst r t.
  exists header,offset; repeat split; reflexivity.
Qed.
Theorem grow_head2_success p k sa s r t : step p k (growHead2 sa) s=Ok (r,t) ->
  U (add (locals s 6) (mul (locals s 1) (W 2)))<=U (locals s 4) /\
  bound (W 0) (words (heap s) (tierA sa (locals s 0)))=true /\
  r=Normal /\ t=growHead2State sa s.
Proof.
  unfold growHead2; cbn [step evalC evalE evalBin evalCmp bind].
  destruct (U (locals s 4)<?U (add (locals s 6) (mul (locals s 1) (W 2)))) eqn:Room;
    cbn [bind]; [discriminate|].
  destruct (bound (W 0) (words (heap s) (tierA sa (locals s 0)))) eqn:Bound;
    cbn [bind]; [|discriminate].
  intro Run; injection Run as Signal State; subst r t; apply Z.ltb_ge in Room.
  repeat split; assumption || reflexivity.
Qed.
Theorem grow_head3_success p k s r t : step p k growHead3 s=Ok (r,t) ->
  r=Normal /\ t=growHead3State s.
Proof.
  cbn [growHead3 step evalE bind setLoc heap locals Nat.eqb]; intro Run;
    injection Run as Signal State; split; symmetry; assumption.
Qed.
Print Assumptions grow_head2_success.
End AguaLArenaGrowHeadRun.
