(** Converted callee results are the ordinary caller result-copy operation
    on the lower frame; no equality of arbitrary local functions is assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaL AguaLDefAssignAgreement AguaLInlineShift AguaLInlineState AguaLInlineBounds
  AguaLInlineConversionPost AguaLInlineBody.
Import ListNotations AguaL AguaLDefAssignAgreement AguaLInlineShift AguaLInlineState AguaLInlineBounds
  AguaLInlineConversionPost AguaLInlineBody.
Set Implicit Arguments.
Module AguaLInlineCallerPost.
Definition callerResult caller xs (source:result (signal*state)) :=
  match source with
  | Error err=>Error err
  | Ok (r,s)=>Ok (Normal,setLocs (State (heap s) (locals caller)) xs (retVal r)) end.
Definition CallerRelated o := @Related signal (fun _ s t=>Below o s t).
Lemma set_locs_heap xs vs s : heap (setLocs s xs vs)=heap s.
Proof. revert vs s; induction xs; intros; [reflexivity|cbn [setLocs]; rewrite IHxs; reflexivity]. Qed.
Lemma set_locs_saved_locals xs vs m n loc :
  locals (setLocs (State m loc) xs vs)=locals (setLocs (State n loc) xs vs).
Proof. revert vs m n loc; induction xs; intros; [reflexivity|cbn [setLocs setLoc heap locals]; apply IHxs]. Qed.
Lemma shift_frame_caller_result o caller xs vs s t : ShiftFrame o (setLocs caller xs vs) s t ->
  Below o (setLocs (State (heap s) (locals caller)) xs vs) t.
Proof.
  intros [[Heap Loc] Frame]; split.
  - rewrite set_locs_heap; exact Heap.
  - intros x X; rewrite Frame by exact X; destruct caller as [m loc]; cbn [locals].
    exact (f_equal (fun f=>f x) (@set_locs_saved_locals xs vs m (heap s) loc)).
Qed.
Theorem converted_caller_result o caller xs p k source target :
  (forall x,In x xs -> x<o) ->
  Converted o caller xs (step p k (defaultAssignment xs)) source target ->
  CallerRelated o (callerResult caller xs source) target.
Proof.
  intros Low Conv; destruct source as [[r s]|err]; [destruct r|]; cbn [Converted] in Conv.
  - destruct Conv as [t [Frame ->]]; rewrite default_assignment_step; split; [reflexivity|].
    apply shift_frame_caller_result; apply shift_frame_lower_sets; assumption.
  - destruct Conv as [t [Frame ->]]; split; [reflexivity|apply shift_frame_caller_result; exact Frame].
  - destruct Conv as [t [Frame ->]]; split; [reflexivity|apply shift_frame_caller_result; exact Frame].
  - rewrite Conv; reflexivity.
Qed.
Print Assumptions converted_caller_result.
End AguaLInlineCallerPost.
