(** Source-state preserving simulation of actual declaration field control:
    ordered keys, duplicates, reader errors, cursor progress and seen bits. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontInputList AguaLFrontDeclarationMasks
 AguaLFrontDeclCode AguaLFrontDeclRead AguaLFrontDeclReadState AguaLFrontDeclFields AguaLFrontDeclIteration
 AguaLFrontSourceMemberView AguaLFrontSourceDeclMember AguaLFrontSourceDeclReadout AguaLFrontSourceDeclFields
 AguaLFrontSourceSubEnd ScanTypes ScanCursorResult ScanCursorObject.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontInputList AguaLFrontDeclarationMasks
 AguaLFrontDeclCode AguaLFrontDeclRead AguaLFrontDeclReadState AguaLFrontDeclFields AguaLFrontDeclIteration
 AguaLFrontSourceMemberView AguaLFrontSourceDeclMember AguaLFrontSourceDeclReadout AguaLFrontSourceDeclFields
 AguaLFrontSourceSubEnd ScanTypes ScanCursorResult ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceDeclFieldStep.
Inductive DeclSourceStep(State:Type):Type:=
 |DeclDone:word->DeclSourceStep State
 |DeclMore:nat->nat->State->DeclSourceStep State.
Arguments DeclDone{State} _.
Arguments DeclMore{State} _ _ _.
Definition declSourceField{State}(source:Key->option(Slot State))b position key start seen state:=
 match source key with
 |None=>DeclDone(W 0)
 |Some slot=>if negb(Nat.eqb(Nat.land seen(mask slot))0)then DeclDone(W 0)else
  match read slot b start state with
  |Failure _ _=>DeclDone(W 0)
  |Success next endpoint=>if Nat.ltb position endpoint then DeclMore endpoint(Nat.lor seen(mask slot))next else DeclDone(W 0)end end.
Definition DeclSourcePost{State} m (step:DeclSourceStep State) q t:=match step with
 |DeclDone value=>q=Returned[value]
 |DeclMore endpoint seen _=>q=Normal/\DeclState m endpoint false seen t end.
Local Opaque word byte U W eqb evalBin.
Theorem decl_continue_source State m reader fields(source:Key->option(Slot State))
 s i want seen position key start state q t:
 DeclFieldsSource m reader fields source->DeclState m i want seen s->(seen<2048)%nat->
 (position<start<=List.length(frontInput m))%nat->
 declContinueModel reader fields(declSourceMember s(MemberField position key start))=(q,t)->
 DeclSourcePost m(declSourceField source(frontInput m)position key start seen state)q t.
Proof.
 intros Fields Frame SeenBound Bounds Run;destruct Frame as[Heap Cursor Want Seen].
 set(ready:=declSourceMember s(MemberField position key start))in *.
 assert(ReadyHeap:heap ready=m)by exact Heap.
 assert(ReadySeen:locals ready 2%nat=W(Z.of_nat seen))by exact Seen.
 assert(ReadyPosition:locals ready 4%nat=W(Z.of_nat position))by reflexivity.
 assert(ReadyStart:locals ready 6%nat=W(Z.of_nat start))by reflexivity.
 unfold declContinueModel in Run;rewrite(decl_fields_selected reader fields ready key eq_refl)in Run.
 specialize(Fields key);unfold declSourceField.
 destruct(declFind key fields)as[f|]eqn:Found;destruct(source key)as[slot|]eqn:Source;try contradiction.
 2:{ inversion Run;reflexivity. }
 destruct Fields as[Bit[MaskBound Readers]].
 unfold declFieldModel in Run;rewrite ReadySeen,Bit,declaration_and_word in Run by assumption.
 change(W 0)with(W(Z.of_nat 0))in Run.
 rewrite declaration_word_eq in Run by(first[apply declaration_land;assumption|lia]).
 destruct(negb(Nat.eqb(Nat.land seen(mask slot))0));[inversion Run;reflexivity|].
 destruct(Readers position start state Bounds)as[Reader EndBound].
 unfold reader_source_accept in *.
 pose proof(reader_source_accept _ _ _ _ Reader)as Accept.
 pose proof(decl_read_outcome(declReader f)(Z.of_nat(mask slot))
  (reader(declReader f)(heap ready)(locals ready 4%nat)(locals ready 6%nat))ready)as Outcome.
 rewrite ReadyHeap,ReadyPosition,ReadyStart,Accept in Outcome.
 rewrite ReadyHeap,ReadyPosition,ReadyStart in Run.
 destruct(read slot(frontInput m)start state)as[next endpoint|tag error]eqn:Read.
 - cbn[readerEnd]in Outcome,Reader,EndBound.
   destruct(Nat.ltb position endpoint)eqn:Progress.
   + pose proof(decl_read_frame(declReader f)(Z.of_nat(mask slot))
      (reader(declReader f)m(W(Z.of_nat position))(W(Z.of_nat start)))ready)as Saved.
     destruct(declReadModel(declReader f)(Z.of_nat(mask slot))
      (reader(declReader f)m(W(Z.of_nat position))(W(Z.of_nat start)))ready)as[signal last]eqn:Model.
     cbn in Outcome;subst signal;inversion Run;subst q t;split;[reflexivity|].
     specialize(Saved last eq_refl);destruct Saved as[LastHeap[LastCursor[LastWant[LastSeen LastEnd]]]].
     apply Nat.ltb_lt in Progress;pose proof(reader_source_end _ _ _ _ Reader Progress)as Endpoint.
     rewrite Endpoint in LastEnd.
     constructor;cbn[declNext setLoc heap locals Nat.eqb wantCode];try congruence;try reflexivity.
     rewrite LastSeen,ReadySeen;apply declaration_or_word;assumption.
   + destruct(declReadModel(declReader f)(Z.of_nat(mask slot))
      (reader(declReader f)m(W(Z.of_nat position))(W(Z.of_nat start)))ready)as[signal last].
     cbn in Outcome;subst signal;inversion Run;reflexivity.
 - cbn[readerEnd Nat.ltb]in Outcome.
   destruct(declReadModel(declReader f)(Z.of_nat(mask slot))
      (reader(declReader f)m(W(Z.of_nat position))(W(Z.of_nat start)))ready)as[signal last].
   cbn in Outcome;subst signal;inversion Run;reflexivity.
Qed.
Theorem decl_field_bounds State m reader fields(source:Key->option(Slot State))
 position key start seen state endpoint seen' next:
 DeclFieldsSource m reader fields source->(seen<2048)%nat->
 (position<start<=List.length(frontInput m))%nat->
 declSourceField source(frontInput m)position key start seen state=DeclMore endpoint seen' next->
 (position<endpoint<=List.length(frontInput m))%nat/\(seen'<2048)%nat.
Proof.
 intros Fields SeenBound Bounds Step;specialize(Fields key);unfold declSourceField in Step.
 destruct(declFind key fields)as[f|];destruct(source key)as[slot|];try contradiction;try discriminate.
 destruct Fields as[Bit[MaskBound Readers]].
 destruct(negb(Nat.eqb(Nat.land seen(mask slot))0));[discriminate|].
 destruct(Readers position start state Bounds)as[Reader EndBound].
 destruct(read slot(frontInput m)start state)as[value ending|tag error];[|discriminate].
 cbn[readerEnd]in EndBound;destruct(Nat.ltb position ending)eqn:Progress;[|discriminate].
 inversion Step;subst;apply Nat.ltb_lt in Progress;split;[lia|apply declaration_lor;assumption].
Qed.
End AguaLFrontSourceDeclFieldStep.
Print Assumptions AguaLFrontSourceDeclFieldStep.decl_continue_source.
