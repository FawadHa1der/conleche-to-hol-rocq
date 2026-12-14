(** Conditional successful actual call: both SCB branches, all nineteen
    vacate blocks, all counts, PT0/top save/restore, exact memory and caller
    locals. This is not a totality or physical NameStores reset theorem. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLArenaMemory
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetVacate
  AguaLArenaScratchResetTail AguaLArenaScratchResetFrame.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLArenaMemory
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetVacate
  AguaLArenaScratchResetTail AguaLArenaScratchResetFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetInvoke.
Lemma scratch_vac_source : scratchVac =
  AguaLMapSource.AguaLMapSource.mapS Datatypes.S (scratchVacS scratchSlots).
Proof. reflexivity. Qed.
Local Opaque U W scratchVac scratchTail.
Theorem scratch_head_success p fuel s r t :
  step p(exec p fuel)scratchHead s=Ok(r,t) ->
  r=Normal /\ heap t=scratchPreMemory(heap s) /\ locals t 0=locals s 0 /\
  bound(W 62)(words(heap s)(tier0 1))=true.
Proof.
  intro Run;unfold scratchHead in Run;cbn[step evalE bind]in Run.
  destruct(ld64(heap s)(tier0 1)(W 62))as[base|error]eqn:Base;
    cbn[bind step evalC evalE evalCmp setLoc heap locals Nat.eqb]in Run;[|discriminate].
  assert(Ctl:bound(W 62)(words(heap s)(tier0 1))=true).
  { unfold bound;apply Z.ltb_lt;exact(@ld64_bound _ _ _ _ Base). }
  destruct(U scratchLimit<=?U base)eqn:Wrap.
  - cbn[step]in Run.
    destruct(step p(exec p fuel)scratchVac(setLoc s 1 base))
      as[[signal mid]|error]eqn:Vac;cbn[bind]in Run;[|discriminate].
    rewrite scratch_vac_source in Vac.
    destruct(scratch_vac_all p fuel scratchSlots(setLoc s 1 base)signal mid Vac)
      as[Signal[Memory ParamFrame]];subst signal.
    cbn[setLoc heap locals Nat.eqb]in Memory,ParamFrame.
    cbn[step evalE bind]in Run.
    destruct(bound(W 62)(words(heap mid)(tier0 1)))eqn:Room;
      cbn[bind]in Run;[|discriminate].
    inversion Run;subst;split;[reflexivity|];split.
    + unfold scratchPreMemory;rewrite(scratch_load_value _ _ _ _ Base),Wrap.
      cbn[setHeap heap];now rewrite Memory.
    + split;[exact ParamFrame|exact Ctl].
  - cbn[step]in Run;inversion Run;subst;split;[reflexivity|];split.
    + unfold scratchPreMemory;rewrite(scratch_load_value _ _ _ _ Base),Wrap;reflexivity.
    + split;[reflexivity|exact Ctl].
Qed.

Local Opaque scratchHead.
Theorem scratch_reset_success p fuel s values final f :
  lookup p "scratch_reset"=Some exactScratchReset ->
  invoke p(exec p fuel)"scratch_reset"[f]s=Ok(values,final) ->
  values=[W 0] /\ final=setHeap s(scratchResetMemory(heap s)f) /\
  bound(W 62)(words(heap s)(tier0 1))=true.
Proof.
  intros Code Run;unfold invoke in Run;rewrite Code in Run.
  destruct fuel as[|fuel];[discriminate|].
  change(bind(step p(exec p fuel)(Seq scratchHead scratchTail)
    (State(heap s)(localsInit[f])))
    (fun rt=>let '(signal,t):=rt in Ok(retVal signal,State(heap t)(locals s)))=
    Ok(values,final))in Run.
  cbn[step]in Run.
  destruct(step p(exec p fuel)scratchHead(State(heap s)(localsInit[f])))
    as[[signal mid]|error]eqn:Head;cbn[bind]in Run;[|discriminate].
  destruct(scratch_head_success p fuel _ signal mid Head)
    as[Signal[Memory[ParamFrame Ctl]]];subst signal.
  cbn[heap locals localsInit nth]in Memory,ParamFrame,Ctl.
  destruct(step p(exec p fuel)scratchTail mid)as[[signal last]|error]eqn:Tail;
    cbn[bind]in Run;[|discriminate].
  destruct(scratch_tail_success p(exec p fuel)mid signal last Tail)as[Signal Last].
  subst signal;cbn[retVal]in Run;inversion Run;subst values final.
  split;[reflexivity|];split;[|exact Ctl].
  unfold scratchResetMemory,setHeap;rewrite Last,Memory,ParamFrame;reflexivity.
Qed.

Theorem scratch_reset_zero_state_frame p fuel s values final :
  lookup p "scratch_reset"=Some exactScratchReset ->
  invoke p(exec p fuel)"scratch_reset"[W 0]s=Ok(values,final) ->
  values=[W 0] /\ locals final=locals s /\
  heap final=scratchResetMemory(heap s)(W 0) /\ ScratchFrame(heap s)(heap final).
Proof.
  intros Code Run;destruct(scratch_reset_success p fuel s values final(W 0)Code Run)
    as[Values[Final Ctl]];subst final;split;[exact Values|].
  split;[reflexivity|];split;[reflexivity|apply scratch_reset_frame].
Qed.
End AguaLArenaScratchResetInvoke.
Print Assumptions AguaLArenaScratchResetInvoke.scratch_reset_zero_state_frame.
