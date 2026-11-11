(** Exact successful execution of the source constructor find template,
    after its actual parameter renaming and packed query construction. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLMapState AguaLMapExec
  AguaLArenaFindCode AguaLArenaFindHead AguaLArenaFindModel AguaLArenaFindLoop AguaLArenaFindReturns
  AguaLArenaFindRenaming AguaLArenaKeyedProbe.
Import ListNotations X64Words AguaL AguaLMapSource AguaLMapState AguaLMapExec
  AguaLArenaFindCode AguaLArenaFindHead AguaLArenaFindModel AguaLArenaFindLoop AguaLArenaFindReturns
  AguaLArenaFindRenaming AguaLArenaKeyedProbe.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaKeyedFindBody.
Local Opaque U W keyedProbe.
Theorem keyed_find_body p fuel sa nk s r t : locals s (lvF nk 4)=W 0 ->
  step p (exec p fuel) (keyedFindBody sa nk) s=Ok (r,t) ->
  r=Returned (keyedProbe sa (heap s) (locals s 0) (locals s (lvF nk 1)) (exactQueryValue nk s)) /\
  heap t=heap s /\ keyedProbe sa (heap s) (locals s 0) (locals s (lvF nk 1)) (exactQueryValue nk s)<>[].
Proof.
  intros Counter Run; unfold keyedFindBody in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (mapS (lvF nk) (findHead sa)) s) as [[sig mid]|err] eqn:Head;
    cbn [bind] in Run; [|discriminate].
  assert (HeadRun:exec p (Datatypes.S fuel) (mapS (lvF nk) (findHead sa)) s=Ok (sig,mid)) by exact Head.
  destruct (map_exec_back p (Datatypes.S fuel) (lvF nk) (findHead sa) (pullLocals (lvF nk) s) s sig mid
    (lv_injective nk) (pull_renamed _ _) HeadRun) as [source [SourceHead HeaderFrame]].
  destruct (find_head_success p (exec p fuel) sa (pullLocals (lvF nk) s) sig source SourceHead)
    as [header [offset [generation [Header [Offset [Generation [Signal State]]]]]]].
  subst sig source; cbn [step] in Run.
  rewrite exact_query_eval,(mapped_head_key_frame nk sa p (exec p fuel) s Normal mid Head) in Run; cbn [bind] in Run.
  set (canonical:=setLoc (headState (pullLocals (lvF nk) s) header offset generation) 7 (exactQueryValue nk s)).
  set (ready:=setLoc mid (lvF nk 7) (exactQueryValue nk s)) in *.
  assert (ReadyFrame:Renamed (lvF nk) canonical ready) by (apply renamed_set; [apply lv_injective|exact HeaderFrame]).
  destruct (step p (exec p fuel) (mapS (lvF nk) (exactFindLoop sa)) ready) as [[sig last]|err] eqn:Loop;
    cbn [bind] in Run; [|discriminate].
  assert (LoopRun:exec p (Datatypes.S fuel) (mapS (lvF nk) (exactFindLoop sa)) ready=Ok (sig,last)) by exact Loop.
  destruct (map_exec_back p (Datatypes.S fuel) (lvF nk) (exactFindLoop sa) canonical ready sig last
    (lv_injective nk) ReadyFrame LoopRun) as [source [SourceLoop LoopFrame]].
  destruct (exact_find_loop p (Datatypes.S fuel) sa canonical sig source SourceLoop) as [Memory [Normal|Return]].
  - destruct Normal as [Signal Model]; subst sig; cbn [step evalE bind] in Run; discriminate.
  - destruct Return as [values [Signal Model]]; subst sig; inversion Run; subst r t.
    assert (Ready:exactProbeAt sa canonical=keyedProbe sa (heap s) (locals s 0) (locals s (lvF nk 1)) (exactQueryValue nk s)).
    { apply (keyed_find_ready sa (pullLocals (lvF nk) s) header offset generation (exactQueryValue nk s)); assumption. }
    split; [rewrite <-Ready,Model; reflexivity|split].
    + rewrite (proj1 LoopFrame),Memory; reflexivity.
    + rewrite <-Ready,Model; apply find_loop_return with (p:=p) (fuel:=Datatypes.S fuel) (sa:=sa) (s:=canonical) (t:=source); exact SourceLoop.
Qed.
Print Assumptions keyed_find_body.
End AguaLArenaKeyedFindBody.
