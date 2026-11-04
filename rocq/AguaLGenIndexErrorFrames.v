(** Failure up to an optimized index guard. The unreachable read/store tail
    is arbitrary, so one proved rule applies to every element width. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64RegFrame X64RegisterExit AguaL AguaLErrorFacts
  AguaLExprFacts AguaLExprBinary AguaLGen AguaLGenObserve AguaLGenLea AguaLGenAlu
  AguaLGenContract AguaLGenCorrect AguaLGenFramedErrorContract AguaLGenGuardFrames.
Import ListNotations X64Words X64 X64RegFrame X64RegisterExit AguaLErrorFacts
  AguaLExprFacts AguaLExprBinary AguaLGen AguaLGenObserve AguaLGenLea AguaLGenAlu
  AguaLGenContract AguaLGenCorrect AguaLGenFramedErrorContract AguaLGenGuardFrames.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenIndexErrorFrames.
Theorem direct_index_guard_error c w l root i ln ck dst fr d n r suffix :
  Pre c w l d root dst fr -> Facts (core c) w l d i -> regOf (core c) i=Some r ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> n<=U j) ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> ck=false -> U j<n) ->
  RegExits (checkReg ck r ln++suffix) "ca_error"%string (allowed dst fr) d.
Proof.
  intros P FI Reg Len Fit Failure Skip.
  destruct (@simple_total i l (@regOf_simple (core c) i r Reg)) as [j EI].
  assert (Checked : ck=true) by (destruct ck; [reflexivity|pose proof (Skip j EI eq_refl); pose proof (Failure j EI); lia]).
  assert (Index : regs d r=j) by (eapply regOf_ready; [exact Reg|eapply facts_simple; [exact FI|eapply regOf_simple; exact Reg|exact EI]]).
  rewrite Checked; apply reg_exits_suffix; eapply checkReg_exits; [exact Len|exact Fit|rewrite Index; apply Failure,EI].
Qed.
Theorem generated_index_guard_error c w l root i ln ck dst fr d n ci suffix :
  FramedErrorCorrect c w l i -> gen c i dst fr=Some ci -> Pre c w l d root dst fr ->
  Layouts (core c) i -> Analysis c l -> Facts (core c) w l d i -> RegSafe (core c) i (allowed dst fr) ->
  AddressFree (allowed dst fr) ln -> load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> n<=U j) ->
  (forall j,AguaL.evalE i l=AguaL.Ok j -> ck=false -> U j<n) ->
  RegExits (ci++checkReg ck dst ln++suffix) "ca_error"%string (allowed dst fr) d.
Proof.
  intros IH GI P LI Analysis FI SI LnFree Len Fit Failure Skip.
  assert (PI : Pre c w l d i dst fr) by (exact (pre_initial_child i P FI SI)).
  destruct (AguaL.evalE i l) as [j|err] eqn:EI.
  - assert (Checked : ck=true) by (destruct ck; [reflexivity|pose proof (Skip j eq_refl eq_refl); pose proof (Failure j eq_refl); lia]).
    rewrite Checked; eapply reg_exits_prefix; [exact (@gen_correct c w l i LI dst fr d j ci GI EI PI)|].
    intros di V; split; [exact (rv_frame V)|]. apply reg_exits_suffix; eapply checkReg_exits; [|exact Fit|rewrite (rv_value V); apply Failure; reflexivity].
    rewrite (rf_memory (rv_frame V)),(addr_regFrame (rv_frame V) LnFree); exact Len.
  - apply reg_exits_suffix; eapply IH; [exact GI|exact EI|exact PI|exact LI|exact Analysis].
Qed.
Print Assumptions generated_index_guard_error.
End AguaLGenIndexErrorFrames.
