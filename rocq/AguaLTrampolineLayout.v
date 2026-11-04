(** Directive-index geometry of the exact trampoline. Labels are related
    to decoded byte addresses only through the explicit Host laws. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare
  AguaLCompileValues AguaLCompileProgram AguaLTrampolineParts AguaLTrampolineFinish.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare
  AguaLCompileValues AguaLCompileProgram AguaLTrampolineParts AguaLTrampolineFinish.
Open Scope string_scope.
Set Implicit Arguments.
Module AguaLTrampolineLayout.
Definition burnSite t np start := (start+1+List.length (enteringCode t np))%nat.
Definition callSite t np start := (burnSite t np start+2)%nat.
Definition finishSite t np start := (callSite t np start+11)%nat.
Definition successSite t np start := (finishSite t np start+9)%nat.
Record TrampolineSegments prog t entry count np start : Prop := {
  segment_enter : Segment prog start [Label "ca_enter"];
  segment_entering : Segment prog (start+1) (enteringCode t np);
  segment_burn : Segment prog (burnSite t np start) burnFuel;
  segment_status : Segment prog (callSite t np start) (statusCode entry);
  segment_finish : Segment prog (finishSite t np start) (finishCode t np);
  segment_success : Segment prog (successSite t np start) (successCode t entry count)
}.
Theorem trampoline_segments prog t entry count np start : Segment prog start (trampoline t entry count np) ->
  TrampolineSegments prog t entry count np start.
Proof.
  intro Whole; rewrite trampoline_parts in Whole.
  pose proof (@segment_app_right _ _ _ _ Whole) as Body.
  change (Segment prog (start+1) (enteringCode t np++burnFuel++statusCode entry++finishCode t np++successCode t entry count)) in Body.
  pose proof (@segment_app_right _ _ _ _ Body) as Burn.
  change (Segment prog (burnSite t np start) (burnFuel++statusCode entry++finishCode t np++successCode t entry count)) in Burn.
  pose proof (@segment_app_right _ _ _ _ Burn) as Status.
  change (Segment prog (callSite t np start) (statusCode entry++finishCode t np++successCode t entry count)) in Status.
  pose proof (@segment_app_right _ _ _ _ Status) as Finish.
  change (Segment prog (finishSite t np start) (finishCode t np++successCode t entry count)) in Finish.
  pose proof (@segment_app_right _ _ _ _ Finish) as Success.
  change (Segment prog (successSite t np start) (successCode t entry count)) in Success.
  constructor; try (eapply segment_app_left; eassumption); exact Success.
Qed.
Lemma segment_offset prog k block j d : Segment prog k block -> nth_error block j=Some d ->
  Segment prog (k+j) [d].
Proof. intros S At [|[|i]] x Eq; [inversion Eq; subst x; rewrite Nat.add_0_r; apply S,At|discriminate|discriminate]. Qed.
Lemma segment_slice prog k block offset part : Segment prog k block ->
  (forall j d,nth_error part j=Some d -> nth_error block (offset+j)=Some d) -> Segment prog (k+offset) part.
Proof. intros S Slice j d At; replace (k+offset+j)%nat with (k+(offset+j))%nat by lia; apply S,Slice,At. Qed.
Theorem trampoline_entry_label prog (h:Host prog) t entry count np start : TrampolineSegments prog t entry count np start ->
  labels (hostExecutable h) "ca_enter"=addrOf h (start+1).
Proof.
  intro Segs; pose proof (@segment_label prog h start "ca_enter" [] (segment_enter Segs)) as E.
  replace (Datatypes.S start) with (start+1)%nat in E by lia; exact E.
Qed.
Print Assumptions trampoline_segments.
End AguaLTrampolineLayout.
