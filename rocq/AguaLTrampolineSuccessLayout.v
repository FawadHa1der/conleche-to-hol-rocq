(** Exact ca_ok label, zero-padding block, and final status jump. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare AguaLCompileValues AguaLCompileProgram AguaLTable
  AguaLTrampolineParts AguaLTrampolineStatus AguaLTrampolineStatusLayout.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare AguaLCompileValues AguaLCompileProgram AguaLTable
  AguaLTrampolineParts AguaLTrampolineStatus AguaLTrampolineStatusLayout.
Open Scope string_scope.
Set Implicit Arguments.
Module AguaLTrampolineSuccessLayout.
Definition paddingCode t entry count := loadRes (trampolineContext t entry) 0 count (nres t-count).
Record SuccessLayout prog (h:Host prog) t entry count site : Prop := {
  success_label : labels (hostExecutable h) "ca_ok"=addrOf h (site+1);
  success_padding : Segment prog (site+1) (paddingCode t entry count);
  success_status : Segment prog (site+1+List.length (paddingCode t entry count)) (statusJump 0%Z)
}.
Theorem success_layout prog (h:Host prog) t entry count site : Segment prog site (successCode t entry count) ->
  SuccessLayout h t entry count site.
Proof.
  intro Code; assert (Tail:Segment prog (site+1) (paddingCode t entry count++statusJump 0%Z)).
  { exact (@segment_app_right _ _ [Label "ca_ok"] _ Code). }
  constructor.
  - replace (site+1)%nat with (site+0+1)%nat by lia; eapply label_offset; [exact Code|reflexivity].
  - eapply segment_app_left,Tail.
  - exact (@segment_app_right _ _ _ _ Tail).
Qed.
Print Assumptions success_layout.
End AguaLTrampolineSuccessLayout.
