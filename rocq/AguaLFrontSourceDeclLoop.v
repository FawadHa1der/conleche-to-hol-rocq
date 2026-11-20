(** End-to-end loop simulation of computed emitted declaration control into
    the source slot parser. Source payload state is threaded through every
    read, including nested readers, rather than supplied as an endpoint. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontDeclIteration AguaLFrontDeclLoop
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectMember AguaLFrontSourceDeclMember AguaLFrontSourceDeclClose
 AguaLFrontSourceDeclFields AguaLFrontSourceDeclFieldStep AguaLFrontSourceSubEnd
 ScanTypes ScanCursorResult ScanCursorObject.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontDeclIteration AguaLFrontDeclLoop
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectMember AguaLFrontSourceDeclMember AguaLFrontSourceDeclClose
 AguaLFrontSourceDeclFields AguaLFrontSourceDeclFieldStep AguaLFrontSourceSubEnd
 ScanTypes ScanCursorResult ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceDeclLoop.
Definition sourceOptionEnd{State}(result:option(State*nat)):=match result with
 |None=>W 0|Some(_,endpoint)=>W(Z.of_nat endpoint)end.
Lemma result_option_end State(result:Result State):
 sourceOptionEnd(successOnly result)=W(Z.of_nat(readerEnd result)).
Proof. destruct result;reflexivity. Qed.
Lemma source_field_equation State(source:Key->option(Slot State))required b seen state position key start:
 sourceOptionEnd(finishComplete source required b seen state(MemberField position key start))=
 match declSourceField source b position key start seen state with
 |DeclDone value=>value
 |DeclMore endpoint nextSeen next=>sourceOptionEnd(successOnly(scanLoop source required b endpoint false nextSeen next))end.
Proof.
 unfold declSourceField;cbn[finishComplete];destruct(source key)as[slot|];[|reflexivity].
 destruct(negb(Nat.eqb(Nat.land seen(mask slot))0));[reflexivity|].
 destruct(read slot b start state)as[next endpoint|tag error];[destruct(Nat.ltb position endpoint)|];reflexivity.
Qed.
Local Opaque word byte U W.
Theorem decl_loop_source State m reader fields(source:Key->option(Slot State))required count:
 DeclFieldsSource m reader fields source->
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->(required<2048)%nat->
 forall s i want seen state values last,
 DeclState m i want seen s->Z.of_nat i<wordModulus->(seen<2048)%nat->
 declLoopFuel count reader fields(Z.of_nat required)s=Some(values,last)->
 values=[W(Z.of_nat(readerEnd(scanLoop source required(frontInput m)i want seen state)))].
Proof.
 intros Fields Size Required;induction count as[|count IH];intros s i want seen state values last Frame Index SeenBound Run;
 [discriminate|].
 rewrite <-result_option_end,object_member.
 cbn[declLoopFuel]in Run;rewrite(decl_iteration_view reader fields(Z.of_nat required)s m i want seen Frame Size Index)in Run.
 destruct(memberView(frontInput m)i want)as[|position trailing|position key start]eqn:View.
 - rewrite decl_source_bad in Run;inversion Run;reflexivity.
 - rewrite decl_source_close in Run.
   rewrite(decl_close_source s position trailing seen required(decl_seen _ _ _ _ _ Frame)SeenBound Required)in Run.
   inversion Run;unfold declCloseSource;cbn[finishComplete];
   destruct(trailing&&negb(Nat.eqb seen 0)),(negb(Nat.eqb(Nat.land seen required)required));reflexivity.
 - rewrite decl_source_field in Run;rewrite source_field_equation.
   destruct(member_field_bounds _ _ _ _ _ _ View)as[Position[Start Bound]].
   destruct(declContinueModel reader fields(declSourceMember s(MemberField position key start)))as[q t]eqn:Step.
   pose proof(decl_continue_source State m reader fields source s i want seen position key start state q t
     Fields Frame SeenBound ltac:(lia)Step)as Post.
   destruct(declSourceField source(frontInput m)position key start seen state)as[value|endpoint nextSeen next]eqn:SourceStep.
   + cbn[DeclSourcePost]in Post;subst q;inversion Run;reflexivity.
   + destruct Post as[Signal NextFrame];subst q.
     destruct(decl_field_bounds State m reader fields source position key start seen state endpoint nextSeen next
      Fields SeenBound ltac:(lia)SourceStep)as[EndBound NextSeen].
     rewrite result_option_end;apply(IH t endpoint false nextSeen next values last NextFrame);try assumption.
     assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map);lia.
Qed.
End AguaLFrontSourceDeclLoop.
Print Assumptions AguaLFrontSourceDeclLoop.decl_loop_source.
