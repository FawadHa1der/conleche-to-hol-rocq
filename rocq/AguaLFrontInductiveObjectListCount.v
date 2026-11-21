(** Actual cursor guards imply a strict machine-word bound on the number
    of object appends, discharging counter wrap without a supplied bound. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInductiveObjectListAppend
 AguaLFrontInductiveObjectListIteration AguaLFrontInductiveObjectListTrace.
Import ListNotations X64Words AguaL AguaLFrontInductiveObjectListAppend
 AguaLFrontInductiveObjectListIteration AguaLFrontInductiveObjectListTrace.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveObjectListCount.
Local Opaque U W add.
Theorem ind_object_trace_count_bound p s count signal final:
 IndObjectListTrace p s count signal final->Z.of_nat count+U(locals s 2)<wordModulus.
Proof.
 intro Trace;induction Trace as[s signal final Closed|s middle count signal final Bound Keep Skipped Tail IH|
 s middle count signal final fuel Bound Keep Added Tail IH].
 - pose proof(U_range(locals s 2));cbn[Nat2Z.inj_0];lia.
 - destruct Skipped as[b[Byte[NotClose[NotObject[Memory[Count Cursor]]]]]].
   rewrite Cursor,add_unsigned in IH;change(U(W 1))with 1 in IH.
   pose proof(U_range(locals s 2))as CursorRange;pose proof(U_range(len8(heap s)243))as LimitRange.
   rewrite Z.mod_small in IH by lia;lia.
 - destruct Added as[b[Byte[Object Append]]].
   destruct(ind_object_list_append_locals p(exec p fuel)(setLoc s 5(W(UB b)))middle Append)
   as[_[_[_[_ Progress]]]];cbn[locals setLoc Nat.eqb]in Progress.
   rewrite Nat2Z.inj_succ;lia.
Qed.
Theorem ind_object_count_after count initial:
 U(indObjectCountAfter count initial)=(U initial+Z.of_nat count)mod wordModulus.
Proof.
 revert initial;induction count as[|count IH];intro initial;cbn[indObjectCountAfter].
 - rewrite Z.add_0_r,Z.mod_small;[reflexivity|apply U_range].
 - rewrite IH,add_unsigned;change(U(W 1))with 1;rewrite Z.add_mod_idemp_l by discriminate.
   rewrite Nat2Z.inj_succ;f_equal;lia.
Qed.
Theorem ind_object_trace_counter p s objects signal final:
 IndObjectListTrace p s objects signal final->locals s 4=W 0->
 exists count ending,signal=Returned[locals s 3;count;ending]/\U count=Z.of_nat objects/\Z.of_nat objects<wordModulus.
Proof.
 intros Trace Zero;destruct(ind_object_trace_return p s objects signal final Trace)as[count[ending[Returned Count]]].
 pose proof(ind_object_trace_count_bound p s objects signal final Trace)as Bound.
 pose proof(U_range(locals s 2))as Range;assert(Size:Z.of_nat objects<wordModulus)by lia.
 exists count,ending;split;[exact Returned|split;[|exact Size]].
 rewrite Count,Zero,ind_object_count_after;change(U(W 0))with 0;rewrite Z.add_0_l,Z.mod_small;lia.
Qed.
End AguaLFrontInductiveObjectListCount.
Print Assumptions AguaLFrontInductiveObjectListCount.ind_object_trace_counter.
