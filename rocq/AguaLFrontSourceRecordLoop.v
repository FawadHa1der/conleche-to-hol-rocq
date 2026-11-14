(** Total typed source record loop with its exact branch equation. The finite
    budget is derived from the actual member/value endpoint progress. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSourceRecordStep.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSourceRecordStep.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordLoop.
Fixpoint recordSourceFuel fuel m kind required i want seen o:option(list word):=match fuel with
 |0=>None|Datatypes.S fuel=>match recordStep m kind required i want seen o with
 |RecordDone values=>Some values
 |RecordMore endpoint seen' next=>recordSourceFuel fuel m kind required endpoint false seen' next end end.
Theorem source_record_complete fuel m kind required i want seen o:
 seen<32 ->List.length(frontInput m)-i<fuel ->
 exists values,recordSourceFuel fuel m kind required i want seen o=Some values.
Proof.
 revert i want seen o;induction fuel as[|fuel IH];intros i want seen o Seen Enough;[lia|].
 cbn[recordSourceFuel];destruct(recordStep m kind required i want seen o)as[values|endpoint seen' next]eqn:Step;[eauto|].
 destruct(record_more_bounds _ _ _ _ _ _ _ _ _ _ Seen Step)as[Progress[Bound NextSeen]];apply IH;lia.
Qed.
Theorem source_record_unique fuel fuel' m kind required i want seen o values values':
 recordSourceFuel fuel m kind required i want seen o=Some values ->
 recordSourceFuel fuel' m kind required i want seen o=Some values' ->values=values'.
Proof.
 revert fuel' i want seen o;induction fuel as[|fuel IH];intros[|fuel']i want seen o Run Other;try discriminate.
 cbn[recordSourceFuel]in Run,Other;destruct(recordStep m kind required i want seen o);
 [congruence|eapply IH;eassumption].
Qed.
Definition recordSourceLoop m kind required i want seen o:=
 match recordSourceFuel(Datatypes.S(List.length(frontInput m)))m kind required i want seen o with
 |Some values=>values|None=>subRecordError end.
Theorem source_record_value fuel m kind required i want seen o values:
 seen<32 ->recordSourceFuel fuel m kind required i want seen o=Some values ->
 values=recordSourceLoop m kind required i want seen o.
Proof.
 intros Seen Run;destruct(source_record_complete(Datatypes.S(List.length(frontInput m)))m kind required i want seen o Seen ltac:(lia))as[canonical Complete].
 pose proof(source_record_unique _ _ _ _ _ _ _ _ _ _ _ Run Complete)as Same.
 unfold recordSourceLoop;rewrite Complete;exact Same.
Qed.
Theorem source_record_model fuel m kind required i want seen o:
 seen<32 ->List.length(frontInput m)-i<fuel ->
 recordSourceFuel fuel m kind required i want seen o=Some(recordSourceLoop m kind required i want seen o).
Proof.
 intros Seen Enough;destruct(source_record_complete fuel m kind required i want seen o Seen Enough)as[values Run].
 rewrite <- (source_record_value _ _ _ _ _ _ _ _ _ Seen Run);exact Run.
Qed.
Theorem source_record_equation m kind required i want seen o:seen<32 ->
 recordSourceLoop m kind required i want seen o=
 match recordStep m kind required i want seen o with
 |RecordDone values=>values|RecordMore endpoint seen' next=>recordSourceLoop m kind required endpoint false seen' next end.
Proof.
 intro Seen;unfold recordSourceLoop at 1;cbn[recordSourceFuel].
 destruct(recordStep m kind required i want seen o)as[values|endpoint seen' next]eqn:Step;[reflexivity|].
 destruct(record_more_bounds _ _ _ _ _ _ _ _ _ _ Seen Step)as[Progress[Bound NextSeen]].
 rewrite source_record_model by lia;reflexivity.
Qed.
End AguaLFrontSourceRecordLoop.
Print Assumptions AguaLFrontSourceRecordLoop.source_record_complete.
Print Assumptions AguaLFrontSourceRecordLoop.source_record_equation.
