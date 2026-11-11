(** Complete checked execution of the growth setup, expressed using the
    actual initial header reads rather than extra execution hypotheses. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaGrowHeadCode AguaLArenaGrowHeadRun.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaGrowHeadCode AguaLArenaGrowHeadRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowHeadState.
Definition growHeadState sa s := growHead3State (growHead2State sa (growHead1State sa s
  (readWord (heap s) (tierA sa (locals s 0)) (W 0))
  (readWord (heap s) (tierA sa (locals s 0)) (W 1)))).
Local Opaque U W.
Theorem grow_head_success p k sa s r t : step p k (growHead sa) s=Ok (r,t) ->
  r=Normal /\ t=growHeadState sa s /\
  U (add (readWord (heap s) (tierA sa (locals s 0)) (W 1))
    (mul (mul (add (readWord (heap s) (tierA sa (locals s 0)) (W 0)) (W 8)) (W 2)) (W 2)))<=
  U (sub (len64 (heap s) (tierA sa (locals s 0))) (W 2)).
Proof.
  cbn [growHead step];
    destruct (step p k (growHead1 sa) s) as [[signal first]|err] eqn:First;
    cbn [bind]; [|discriminate].
  destruct (grow_head1_success p k sa s signal first First) as [header [offset [H [O [Signal State]]]]].
  subst signal first; cbn [bind].
  destruct (step p k (growHead2 sa) (growHead1State sa s header offset)) as [[signal second]|err] eqn:Second;
    cbn [bind]; [|discriminate].
  destruct (grow_head2_success p k sa _ signal second Second) as [Room [Bound [Signal State]]].
  subst signal second; intro Run; apply grow_head3_success in Run; destruct Run as [Signal State]; subst r t.
  assert (Header:readWord (heap s) (tierA sa (locals s 0)) (W 0)=header) by (unfold readWord,getD; rewrite H; reflexivity).
  assert (Offset:readWord (heap s) (tierA sa (locals s 0)) (W 1)=offset) by (unfold readWord,getD; rewrite O; reflexivity).
  split; [reflexivity|]; split.
  - unfold growHeadState; rewrite Header,Offset; reflexivity.
  - rewrite Header,Offset; exact Room.
Qed.
Print Assumptions grow_head_success.
End AguaLArenaGrowHeadState.
