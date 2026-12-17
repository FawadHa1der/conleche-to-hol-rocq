(** Actual ca_start after the first phase. The code tests status before
    it inspects the marker. In the marked case it removes the high bit,
    passes that value in RDX, pushes the physical address ca_drv_done
    and CALLs ca_check_seq. No fresh flag bit is consumed. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Proofs X64CallHoare X64ExecutionBound
  X64NumericExecution X64ReservedRows X64ReplyRows X64ReplyFinish
  AguaLDriverBranches AguaLDriverNextState.
Import ListNotations X64Words X64 X64Memory X64Proofs X64CallHoare X64ExecutionBound
  X64NumericExecution X64ReservedRows X64ReplyRows X64ReplyFinish
  AguaLDriverBranches AguaLDriverNextState.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReplyRoute.
Local Opaque drive numericExecute.

Definition donePC b := offset (routeStart b) 42.
Definition tested d := driverMarkerState (driverStatusState d).
Definition second b d := driverSecondState (tested d) (donePC b).

Lemma status_jump b d :
  Slice (routeStart b) routeOctets (dmem d) ->
  Direct 2 (State d (offset (routeStart b) 0))
    (State (driverStatusState d)
      (if X64Words.eqb (regs d RDX) (W 0) then offset (routeStart b) 6 else donePC b)).
Proof.
  intro Code.
  eapply (direct_step d (State (driverStatusState d) (offset (routeStart b) 4))
    (route_0 b) Code).
  { intro bits. unfold Effect. cbn [interp readOp]. rewrite readReg64. reflexivity. }
  eapply (direct_step (driverStatusState d)
    (State (driverStatusState d)
      (if X64Words.eqb (regs d RDX) (W 0) then offset (routeStart b) 6 else donePC b))
    (route_4 b) Code).
  { intro bits. unfold Effect. cbn [interp].
    assert (Test : test CNE (status (driverStatusState d)) =
        negb (X64Words.eqb (regs d RDX) (W 0))) by exact (cmp_not_equal (regs d RDX) (W 0)).
    rewrite Test. destruct (X64Words.eqb (regs d RDX) (W 0)); reflexivity. }
  apply direct_end.
Qed.

Lemma marker_jump b d :
  Slice (routeStart b) routeOctets (dmem d) ->
  Direct 3 (State (driverStatusState d) (offset (routeStart b) 6))
    (State (tested d)
      (if U (regs d RAX) <? halfModulus then donePC b else offset (routeStart b) 21)).
Proof.
  intro Code.
  set (t := setReg (driverStatusState d) RCX (W halfModulus)).
  eapply (direct_step (driverStatusState d) (State t (offset (routeStart b) 16))
    (route_6 b) Code).
  { intro bits. unfold Effect. cbn [interp readOp]. rewrite writeReg64.
    assert (Wide : W (-9223372036854775808) = W halfModulus).
    { apply U_injective. rewrite !U_W. reflexivity. }
    rewrite Wide. reflexivity. }
  eapply (direct_step t (State (tested d) (offset (routeStart b) 19)) (route_16 b) Code).
  { intro bits. unfold Effect. cbn [interp readOp]. rewrite !readReg64. reflexivity. }
  eapply (direct_step (tested d)
    (State (tested d)
      (if U (regs d RAX) <? halfModulus then donePC b else offset (routeStart b) 21))
    (route_19 b) Code).
  { intro bits. unfold Effect. cbn [interp].
    assert (Test : test CB (status (tested d)) = (U (regs d RAX) <? halfModulus)).
    { rewrite <- driver_half_word. exact (cmp_unsigned_below (regs d RAX) (W halfModulus)). }
    rewrite Test. destruct (U (regs d RAX) <? halfModulus); reflexivity. }
  apply direct_end.
Qed.

Lemma enter_second b d old :
  Slice (routeStart b) routeOctets (dmem d) ->
  load 8 (dmem d) (callSP d) = Some old ->
  Direct 5 (State (tested d) (offset (routeStart b) 21))
    (State (second b d) (seqPC b)).
Proof.
  assert (suffix : forall a,
      Slice (routeStart b) routeOctets (dmem a) ->
      load 8 (dmem a) (callSP a) = Some old ->
      Direct 5 (State a (offset (routeStart b) 21))
        (State (driverSecondState a (donePC b)) (seqPC b))).
  { intros a Code Stack.
    assert (Move : forall x v, regs x R15 = v -> forall bits,
        choose (Effect x (W 0) (offset (routeStart b) 37)
          (Mov64 (Reg R8) (RM (Reg R15)))) bits =
        Some (State (setReg x R8 v) (offset (routeStart b) 37),bits)).
    { intros x v <- bits. unfold Effect. cbn [interp readOp].
      rewrite readReg64,writeReg64. reflexivity. }
    assert (Push : forall x target next, load 8 (dmem x) (callSP x) = Some old ->
        forall bits, choose (Effect x target next (Call EmptyString)) bits =
          Some (State (callState x next) target,bits)).
    { intros x target next Load bits. unfold Effect. cbn [interp]. unfold writeMem.
      assert (Owned : load 8 (dmem (setReg x RSP (sub (regs x RSP) (W 8))))
          (sub (regs x RSP) (W 8)) = Some old) by exact Load.
      rewrite Owned. reflexivity. }
    set (c := driverSubtracted a).
    set (e := setReg c RDX (sub (regs a RAX) (regs a RCX))).
    set (f := setReg e RSI (W 0)). set (g := driverNextState a).
    eapply (direct_step a (State c (offset (routeStart b) 24)) (route_21 b) Code).
    { intro bits. unfold Effect. cbn [interp readOp]. rewrite !readReg64,writeReg64. reflexivity. }
    eapply (direct_step c (State e (offset (routeStart b) 27)) (route_24 b) Code).
    { intro bits. unfold Effect. cbn [interp readOp]. rewrite readReg64,writeReg64. reflexivity. }
    eapply (direct_step e (State f (offset (routeStart b) 34)) (route_27 b) Code).
    { intro bits. unfold Effect. cbn [interp readOp]. rewrite writeReg64. reflexivity. }
    eapply (direct_step f (State g (offset (routeStart b) 37)) (route_34 b) Code).
    { exact (Move f (regs a R15) eq_refl). }
    eapply (direct_step g (State (driverSecondState a (donePC b)) (seqPC b)) (route_37 b) Code).
    { exact (Push g (seqPC b) (donePC b) Stack). }
    apply direct_end. }
  intros Code Stack. exact (suffix (tested d) Code Stack).
Qed.

Lemma second_values b d :
  regs (second b d) RDX = sub (regs d RAX) (W halfModulus) /\
  regs (second b d) RSI = W 0 /\ regs (second b d) R8 = regs d R15 /\
  load 8 (dmem (second b d)) (regs (second b d) RSP) = Some (U (donePC b)).
Proof.
  split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
  exact (call_return_word (driverNextState (tested d)) (donePC b)).
Qed.

Theorem choose_route b d old :
  Slice (routeStart b) routeOctets (dmem d) ->
  load 8 (dmem d) (callSP d) = Some old ->
  let start := State d (offset (routeStart b) 0) in
  (regs d RDX <> W 0 /\ Direct 2 start (State (driverStatusState d) (donePC b))) \/
  (regs d RDX = W 0 /\ U (regs d RAX) < halfModulus /\
     Direct 5 start (State (tested d) (donePC b))) \/
  (regs d RDX = W 0 /\ halfModulus <= U (regs d RAX) /\
     Direct 10 start (State (second b d) (seqPC b))).
Proof.
  intros Code Stack start.
  pose proof (status_jump b d Code) as Status.
  destruct (X64Words.eqb (regs d RDX) (W 0)) eqn:Zero.
  - right. apply eqb_spec in Zero. pose proof (marker_jump b d Code) as Mark.
    destruct (U (regs d RAX) <? halfModulus) eqn:Small.
    + left. split; [exact Zero|]. split; [exact (proj1 (Z.ltb_lt _ _) Small)|].
      exact (direct_more 2 3 _ _ _ Status Mark).
    + right. split; [exact Zero|]. split; [exact (proj1 (Z.ltb_ge _ _) Small)|].
      exact (direct_more 5 5 _ _ _ (direct_more 2 3 _ _ _ Status Mark)
        (enter_second b d old Code Stack)).
  - left. exact (conj (proj1 (eqb_false _ _) Zero) Status).
Qed.
End X64ReplyRoute.
