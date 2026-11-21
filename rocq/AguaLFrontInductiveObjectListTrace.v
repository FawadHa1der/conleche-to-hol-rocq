(** A finite history of the original object-list loop retains its real
    allocator/object calls and derives the exact machine-word append count. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInductiveObjectListCode
 AguaLFrontInductiveObjectListAppend AguaLFrontInductiveObjectListIteration.
Import ListNotations X64Words AguaL AguaLFrontInductiveObjectListCode
 AguaLFrontInductiveObjectListAppend AguaLFrontInductiveObjectListIteration.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveObjectListTrace.
Inductive IndObjectListTrace(p:program):state->nat->signal->state->Prop:=
 |ObjectTraceClose s signal final:IndObjectListClosed s signal final->IndObjectListTrace p s O signal final
 |ObjectTraceSkip s middle count signal final:
   U(locals s 2)<U(len8(heap s)243)->IndObjectListKeep s middle->IndObjectListSkipped s middle->
   IndObjectListTrace p middle count signal final->IndObjectListTrace p s count signal final
 |ObjectTraceAppend s middle count signal final fuel:
   U(locals s 2)<U(len8(heap s)243)->IndObjectListKeep s middle->IndObjectListAdded p(exec p fuel)s middle->
   IndObjectListTrace p middle count signal final->IndObjectListTrace p s(Datatypes.S count)signal final.
Fixpoint indObjectCountAfter(count:nat)(initial:word):word:=match count with
 |O=>initial|Datatypes.S count=>indObjectCountAfter count(add initial(W 1))end.
Local Opaque U W add indObjectListIteration.
Theorem ind_object_list_trace p fuel s signal final:
 exec p fuel indObjectListLoop s=Ok(signal,final)->exists count,IndObjectListTrace p s count signal final.
Proof.
 revert s signal final;induction fuel as[|fuel IH];intros s signal final Run;[discriminate|].
 cbn[exec indObjectListLoop step evalC evalE evalCmp bind]in Run;rewrite X64Words.eqb_refl in Run;cbn[bind]in Run.
 destruct(step p(exec p fuel)indObjectListIteration s)as[[r middle]|error]eqn:Iteration;cbn[bind]in Run;[|discriminate].
 destruct(ind_object_list_iteration p(exec p fuel)s r middle Iteration)as[Closed|[Normal[Keep[Bound Continued]]]].
 - pose proof Closed as[Returned _];subst r;cbn[bind]in Run;injection Run as Signal Final;subst signal final.
   exists O;apply ObjectTraceClose;exact Closed.
 - subst r;cbn[bind]in Run;change(exec p fuel indObjectListLoop middle=Ok(signal,final))in Run.
   destruct(IH middle signal final Run)as[count Tail];destruct Continued as[Skipped|Added].
   + exists count;eapply ObjectTraceSkip;[exact Bound|exact Keep|exact Skipped|exact Tail].
   + exists(Datatypes.S count);eapply ObjectTraceAppend;[exact Bound|exact Keep|exact Added|exact Tail].
Qed.
Theorem ind_object_trace_return p s count signal final:
 IndObjectListTrace p s count signal final->exists total ending,
 signal=Returned[locals s 3;total;ending]/\total=indObjectCountAfter count(locals s 4).
Proof.
 intro Trace;induction Trace as[s signal final Closed|s middle count signal final Bound Keep Skipped Tail IH|
 s middle count signal final fuel Bound Keep Added Tail IH].
 - destruct Closed as[Returned _];exists(locals s 4),(add(locals s 2)(W 1));split;[exact Returned|reflexivity].
 - destruct IH as[total[ending[Returned Count]]];destruct Keep as[Kind[Base Size]].
   destruct Skipped as[b[Byte[NotClose[NotObject[Memory[CountLocal Cursor]]]]]].
   rewrite Base in Returned;rewrite CountLocal in Count;exists total,ending;split;assumption.
 - destruct IH as[total[ending[Returned Count]]];destruct Keep as[Kind[Base Size]].
   destruct Added as[b[Byte[Object Append]]].
   destruct(ind_object_list_append_locals p(exec p fuel)(setLoc s 5(W(UB b)))middle Append)
   as[_[_[_[CountLocal _]]]];cbn[locals setLoc Nat.eqb]in CountLocal.
   rewrite Base in Returned;rewrite CountLocal in Count;exists total,ending;split;[exact Returned|exact Count].
Qed.
End AguaLFrontInductiveObjectListTrace.
Print Assumptions AguaLFrontInductiveObjectListTrace.ind_object_list_trace.
Print Assumptions AguaLFrontInductiveObjectListTrace.ind_object_trace_return.
