(** Complete actual record-loop simulation into the total typed source loop.
    The source record state is maintained through every real field update. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSourceSubVal
 AguaLFrontSubRecordBody AguaLFrontSubRecordLoop AguaLFrontSourceRecordTotal
 AguaLFrontSourceRecordState AguaLFrontSourceRecordField AguaLFrontSourceRecordBody
 AguaLFrontSourceRecordStep AguaLFrontSourceRecordLoop.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSourceSubVal
 AguaLFrontSubRecordBody AguaLFrontSubRecordLoop AguaLFrontSourceRecordTotal
 AguaLFrontSourceRecordState AguaLFrontSourceRecordField AguaLFrontSourceRecordBody
 AguaLFrontSourceRecordStep AguaLFrontSourceRecordLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordSimulation.
Local Opaque word byte U W subBodyModel subValSource recordStep.
Theorem sub_record_loop_source fuel s t m kind required i want seen o values:
 RecordState m kind required i want seen o s ->(seen<32)%nat ->(required<32)%nat ->
 Z.of_nat(List.length(bytes m 243))<wordModulus ->Z.of_nat i<wordModulus ->
 subRecordFuel fuel(subValSource m)s=Some(values,t) ->
 recordSourceFuel fuel m kind required i want seen o=Some values.
Proof.
 revert s t i want seen o;induction fuel as[|fuel IH];intros s t i want seen o State Seen Required Size Index Run;[discriminate|].
 cbn[subRecordFuel]in Run;destruct(subBodyModel fuel(subValSource m)s)as[[q next]|]eqn:Body;[|discriminate].
 pose proof(sub_body_source fuel s next m kind required i want seen o q State Seen Required Size Index Body)as Post.
 cbn[recordSourceFuel];destruct(recordStep m kind required i want seen o)as[output|endpoint seen' payload]eqn:Step.
 - cbn[RecordPost]in Post;subst q;inversion Run;reflexivity.
 - cbn[RecordPost]in Post;destruct Post as[Normal NextState];subst q.
   destruct(record_more_bounds _ _ _ _ _ _ _ _ _ _ Seen Step)as[Progress[Bound NextSeen]].
   apply(IH next t endpoint false seen' payload NextState NextSeen Required Size);[|exact Run].
   assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map);lia.
Qed.
Theorem sub_record_loop_value_source s m kind required i want seen o:
 RecordState m kind required i want seen o s ->(seen<32)%nat ->(required<32)%nat ->
 Z.of_nat(List.length(bytes m 243))<wordModulus ->Z.of_nat i<wordModulus ->
 recordLoopValue m s=recordSourceLoop m kind required i want seen o.
Proof.
 intros State Seen Required Size Index;pose proof State as Frame;
 destruct Frame as[Heap Kind RequiredWord Cursor Want SeenWord Payload].
 destruct(sub_record_source_complete(Datatypes.S(List.length(frontInput m)))s m i want
 Heap Cursor Want Size Index ltac:(lia))as[values[last Run]].
 pose proof(sub_record_loop_source _ _ _ _ _ _ _ _ _ _ _ State Seen Required Size Index Run)as Source.
 unfold recordLoopValue;rewrite Run;apply(source_record_value _ _ _ _ _ _ _ _ _ Seen Source).
Qed.
End AguaLFrontSourceRecordSimulation.
Print Assumptions AguaLFrontSourceRecordSimulation.sub_record_loop_source.
Print Assumptions AguaLFrontSourceRecordSimulation.sub_record_loop_value_source.
