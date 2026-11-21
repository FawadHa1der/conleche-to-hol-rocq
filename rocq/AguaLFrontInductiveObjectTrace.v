(** Complete original object-loop execution derives a finite source-key
    history. Its syntactically checked write footprint retains source bytes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLWordStoreFrame AguaLWordStoreCalls AguaLFrontInputList
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups AguaLFrontInductiveObjectStepModel AguaLFrontInductiveObjectIteration.
Import ListNotations X64Words AguaL AguaLWordStoreFrame AguaLWordStoreCalls AguaLFrontInputList
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups AguaLFrontInductiveObjectStepModel AguaLFrontInductiveObjectIteration.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveObjectTrace.
Inductive IndObjectTrace(p:program):state->bool->nat->signal->state->Prop:=
 |IndObjectTraceClose s want position trailing signal final:
   memberView(frontInput(heap s))(Z.to_nat(U(locals s 0)))want=MemberClose position trailing->
   signal=Returned[add(W(Z.of_nat position))(W 1)]->heap final=heap s->IndObjectTrace p s want O signal final
 |IndObjectTraceField s want position key start middle count signal final fuel:
   memberView(frontInput(heap s))(Z.to_nat(U(locals s 0)))want=MemberField position key start->
   IndObjectStepResult p fuel s(MemberField position key start)Normal middle->
   WordStoreFrame[70;71]%nat(heap s)(heap middle)->
   IndObjectTrace p middle false count signal final->IndObjectTrace p s want(Datatypes.S count)signal final.
Local Opaque U W add indObjectIteration.
Theorem ind_object_loop_trace p calls:
 IndObjectLexicalLookups p->WordStoreClosed[70;71]%nat calls p->calls "ind_member"=true->
 forall fuel s want signal final,locals s 3=W(Z.of_nat(wantCode want))->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 exec p fuel indObjectLoop s=Ok(signal,final)->exists count,IndObjectTrace p s want count signal final.
Proof.
 intros Lookups Safe Member fuel;induction fuel as[|fuel IH];intros s want signal final Want Size Run;[discriminate|].
 cbn[exec indObjectLoop step evalC evalE evalCmp bind]in Run;rewrite X64Words.eqb_refl in Run;cbn[bind]in Run.
 destruct(step p(exec p fuel)indObjectIteration s)as[[r middle]|error]eqn:Iteration;cbn[bind]in Run;[|discriminate].
 pose proof(ind_object_iteration p fuel s want r middle Lookups Want Size Iteration)as Result.
 destruct(memberView(frontInput(heap s))(Z.to_nat(U(locals s 0)))want)as[|position trailing|position key start]eqn:View;
 cbn[IndObjectStepResult]in Result.
 - contradiction.
 - destruct Result as[Returned Heap];subst r;cbn[bind]in Run;injection Run as Signal Final;subst signal final.
   exists O;eapply IndObjectTraceClose;[exact View|reflexivity|exact Heap].
 - pose proof Result as[Normal[values[after[Call[Progress Middle]]]]];subst r;cbn[bind]in Run.
   pose proof(word_store_call[70;71]%nat calls p fuel "ind_member" _ s values after Safe Member Call)as CallFrame.
   destruct(ind_object_field_registers s(heap after)values position key start)as[AfterHeap[_[_[_ NextWant]]]].
   assert(Frame:WordStoreFrame[70;71]%nat(heap s)(heap middle)).
   { rewrite Middle,AfterHeap;exact CallFrame. }
   assert(Want':locals middle 3=W(Z.of_nat(wantCode false)))by(rewrite Middle;exact NextWant).
   assert(Size':Z.of_nat(List.length(AguaL.bytes(heap middle)243))<wordModulus).
   { rewrite(word_store_bytes _ _ _ Frame);exact Size. }
   change(exec p fuel indObjectLoop middle=Ok(signal,final))in Run.
   destruct(IH middle false signal final Want' Size' Run)as[count Trace].
   exists(Datatypes.S count);eapply IndObjectTraceField;[exact View|exact Result|exact Frame|exact Trace].
Qed.
Theorem ind_object_trace_return p s want count signal final:
 IndObjectTrace p s want count signal final->WordStoreFrame[70;71]%nat(heap s)(heap final)/\
 exists position,signal=Returned[add(W(Z.of_nat position))(W 1)]/\(position<List.length(frontInput(heap s)))%nat.
Proof.
 intro Trace;induction Trace as[s want position trailing signal final View Returned Heap|
 s want position key start middle count signal final fuel View Result Frame Trace IH].
 - split;[rewrite Heap;apply word_store_refl|exists position;split;[exact Returned|]].
   exact(proj2(member_close_bounds _ _ _ _ _ View)).
 - destruct IH as[FinalFrame[position'[Returned Bound]]];split.
   + eapply word_store_trans;[exact Frame|exact FinalFrame].
   + exists position';split;[exact Returned|].
     unfold frontInput in Bound|-*;rewrite(word_store_bytes _ _ _ Frame)in Bound;exact Bound.
Qed.
End AguaLFrontInductiveObjectTrace.
Print Assumptions AguaLFrontInductiveObjectTrace.ind_object_loop_trace.
Print Assumptions AguaLFrontInductiveObjectTrace.ind_object_trace_return.
