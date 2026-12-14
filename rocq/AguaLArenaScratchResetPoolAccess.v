(** The actual zero-reset invocation supplies PT0 access. Exact phase
    frames preserve the old pool frontier until the literal top step. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceState
  AguaLArenaMemory AguaLArenaSlots AguaLArenaPool AguaLArenaScratchResetCode
  AguaLArenaScratchResetMemory AguaLArenaScratchResetFrame AguaLArenaScratchResetTail
  AguaLArenaScratchResetInvoke AguaLArenaScratchResetEpoch AguaLArenaScratchResetPoolLaws.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceState
  AguaLArenaMemory AguaLArenaSlots AguaLArenaPool AguaLArenaScratchResetCode
  AguaLArenaScratchResetMemory AguaLArenaScratchResetFrame AguaLArenaScratchResetTail
  AguaLArenaScratchResetInvoke AguaLArenaScratchResetEpoch AguaLArenaScratchResetPoolLaws.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetPoolAccess.
Lemma scratch_pre_sizes m a :
  List.length(words(scratchPreMemory m)a)=List.length(words m a).
Proof.
  unfold scratchPreMemory;destruct(U scratchLimit<=?U _);[|reflexivity].
  rewrite size_set64;apply(proj1(scratch_vac_list_frame scratchSlots m)).
Qed.
Lemma scratch_memory_a_sizes m f a :
  List.length(words(scratchMemoryA m f)a)=List.length(words m a).
Proof.
  unfold scratchMemoryA;rewrite(proj1(scratch_zero_ctl_frame _ _)),!size_set64;reflexivity.
Qed.
Lemma scratch_pre_frontiers m :
  poolTop(scratchPreMemory m)=poolTop m /\ poolSavedTop(scratchPreMemory m)=poolSavedTop m.
Proof.
  unfold scratchPreMemory;destruct(U scratchLimit<=?U _);[|split;reflexivity].
  split;unfold poolTop,poolSavedTop.
  - rewrite read_word_set64_index by (vm_compute;discriminate).
    unfold readWord;rewrite scratch_vac_ctl;reflexivity.
  - rewrite read_word_set64_other by discriminate.
    unfold readWord;rewrite scratch_vac_pt0;reflexivity.
Qed.
Lemma scratch_zero_ctl_saved controls m :
  poolSavedTop(scratchZeroCtlMemory controls m)=poolSavedTop m.
Proof.
  revert m;induction controls as[|index rest IH];intro m;[reflexivity|].
  cbn[scratchZeroCtlMemory];rewrite IH;unfold poolSavedTop.
  apply read_word_set64_other;discriminate.
Qed.
Lemma scratch_memory_a_frontiers m f :
  poolTop(scratchMemoryA m f)=poolTop m /\ poolSavedTop(scratchMemoryA m f)=poolSavedTop m.
Proof.
  unfold scratchMemoryA;split.
  - unfold poolTop;rewrite scratch_zero_ctl_read by
      (unfold scratchCounts;repeat constructor;vm_compute;discriminate).
    rewrite !read_word_set64_index by (vm_compute;discriminate);reflexivity.
  - rewrite scratch_zero_ctl_saved;unfold poolSavedTop.
    rewrite !read_word_set64_other by discriminate;reflexivity.
Qed.
Definition scratchBeforeTop m := scratchMemoryA(scratchPreMemory m)(W 0).
Lemma scratch_before_top_sizes m a :
  List.length(words(scratchBeforeTop m)a)=List.length(words m a).
Proof. unfold scratchBeforeTop;rewrite scratch_memory_a_sizes,scratch_pre_sizes;reflexivity. Qed.
Theorem scratch_before_top_frontiers m :
  poolTop(scratchBeforeTop m)=poolTop m /\ poolSavedTop(scratchBeforeTop m)=poolSavedTop m.
Proof.
  unfold scratchBeforeTop;destruct(scratch_memory_a_frontiers(scratchPreMemory m)(W 0))as[Top Saved].
  rewrite Top,Saved;apply scratch_pre_frontiers.
Qed.
Lemma scratch_before_top_restored_frontier m :
  scratchPersistentTop(scratchBeforeTop m)=scratchPersistentTop m.
Proof.
  destruct(scratch_before_top_frontiers m)as[Top Saved].
  unfold scratchPersistentTop;rewrite Top,Saved;reflexivity.
Qed.
Lemma scratch_ctl62_top_room m : bound(W 62)(words m(tier0 1))=true ->
  bound(W 0)(words m(tier0 1))=true.
Proof.
  unfold bound;intro Room;apply Z.ltb_lt in Room;apply Z.ltb_lt.
  change(62<Z.of_nat(List.length(words m(tier0 1))))in Room.
  rewrite zero_unsigned;lia.
Qed.

Local Opaque U W add sub scratchTop scratchCounts.
Theorem scratch_tail_zero_pt0_room p k s r t : locals s 0=W 0 ->
  step p k scratchTail s=Ok(r,t) -> bound(W 0)(words(heap s)(tier0 62))=true.
Proof.
  unfold scratchTail;generalize scratchCounts as controls.
  intros controls ParameterZero Run;cbn[step evalE bind]in Run.
  destruct(ld64(heap s)(tier0 1)(W 62))as[base|error]eqn:Base;
    cbn[bind step evalE evalBin setLoc heap locals Nat.eqb]in Run;[|discriminate].
  destruct(bound(W 62)(words(heap s)(tier0 1)))eqn:Epoch;
    cbn[bind step evalE setLoc setHeap heap locals Nat.eqb]in Run;[|discriminate].
  destruct(bound(W 1)(words(set64(heap s)(tier0 1)(W 62)
    (add base scratchEpochStep))(tier0 1)))eqn:Flag;
    cbn[bind]in Run;[|discriminate].
  apply scratch_zero_ctl_run in Run.
  apply scratch_top_zero_pt0_room in Run;
    [rename Run into Room|cbn[setHeap setLoc locals Nat.eqb];exact ParameterZero].
  cbn[setHeap setLoc heap]in Room.
  unfold bound in Room |- *.
  rewrite(proj1(scratch_zero_ctl_frame controls _)),!size_set64 in Room;exact Room.
Qed.
Local Opaque scratchHead scratchTail.
Theorem scratch_reset_zero_pt0_room p fuel s values final :
  lookup p "scratch_reset"=Some exactScratchReset ->
  invoke p(exec p fuel)"scratch_reset"[W 0]s=Ok(values,final) ->
  bound(W 0)(words(heap s)(tier0 62))=true.
Proof.
  intros Code Run;unfold invoke in Run;rewrite Code in Run.
  destruct fuel as[|fuel];[discriminate|].
  change(bind(step p(exec p fuel)(Seq scratchHead scratchTail)
    (State(heap s)(localsInit[W 0])))
    (fun rt=>let '(signal,t):=rt in Ok(retVal signal,State(heap t)(locals s)))=
    Ok(values,final))in Run.
  cbn[step]in Run.
  destruct(step p(exec p fuel)scratchHead(State(heap s)(localsInit[W 0])))
    as[[signal mid]|error]eqn:Head;cbn[bind]in Run;[|discriminate].
  destruct(scratch_head_success p fuel _ signal mid Head)
    as[Signal[Memory[ParamFrame Ctl]]];subst signal.
  destruct(step p(exec p fuel)scratchTail mid)as[[signal last]|error]eqn:Tail;
    cbn[bind]in Run;[|discriminate].
  pose proof(scratch_tail_zero_pt0_room p(exec p fuel)mid signal last
    ltac:(rewrite ParamFrame;reflexivity)Tail)as Room.
  rewrite Memory in Room;cbn[heap]in Room.
  unfold bound in Room |- *;rewrite scratch_pre_sizes in Room;exact Room.
Qed.
Theorem scratch_reset_zero_frontiers m :
  bound(W 62)(words m(tier0 1))=true -> bound(W 0)(words m(tier0 62))=true ->
  poolTop(scratchResetMemory m(W 0))=scratchPersistentTop m /\
  poolSavedTop(scratchResetMemory m(W 0))=scratchPersistentTop m.
Proof.
  intros Ctl Pt0.
  assert(TopRoom:bound(W 0)(words(scratchBeforeTop m)(tier0 1))=true).
  { unfold bound;rewrite scratch_before_top_sizes;apply scratch_ctl62_top_room;exact Ctl. }
  assert(SavedRoom:bound(W 0)(words(scratchBeforeTop m)(tier0 62))=true).
  { unfold bound;rewrite scratch_before_top_sizes;exact Pt0. }
  pose proof(scratch_top_zero_frontiers(scratchBeforeTop m)TopRoom SavedRoom)as Frontiers.
  rewrite scratch_before_top_restored_frontier in Frontiers;exact Frontiers.
Qed.
Theorem scratch_reset_success_frontiers p fuel s values final :
  lookup p "scratch_reset"=Some exactScratchReset ->
  invoke p(exec p fuel)"scratch_reset"[W 0]s=Ok(values,final) ->
  poolTop(heap final)=scratchPersistentTop(heap s) /\
  poolSavedTop(heap final)=scratchPersistentTop(heap s).
Proof.
  intros Code Run;pose proof(scratch_reset_zero_pt0_room p fuel s values final Code Run)as Pt0.
  destruct(scratch_reset_success p fuel s values final(W 0)Code Run)as[Values[Final Ctl]].
  subst final;cbn[setHeap heap];apply scratch_reset_zero_frontiers;assumption.
Qed.
End AguaLArenaScratchResetPoolAccess.
Print Assumptions AguaLArenaScratchResetPoolAccess.scratch_reset_zero_pt0_room.
Print Assumptions AguaLArenaScratchResetPoolAccess.scratch_reset_success_frontiers.
