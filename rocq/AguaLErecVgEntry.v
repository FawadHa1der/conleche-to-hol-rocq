(** Source-only draft: recover the allocator call from the actual erec_vg
    invocation, derive its initialized size bound, and keep the original
    post-write reads in the remaining source suffix. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLStage.
From ConLeche Require Import AguaLAbiLayout.
From ConLeche Require Import AguaLAbiInitialHeap.
From ConLeche Require Import AguaLErecAlloc.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaLErecInitializedPool.
From ConLeche Require Import AguaLErecVgCode.
Import ListNotations X64Words AguaL AguaLStage AguaLAbiLayout AguaLAbiInitialHeap
 AguaLErecAlloc AguaLErecAllocMeaning AguaLErecInitializedPool AguaLErecVgCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecVgEntry.
Local Opaque U W vgWrites.
Theorem execution p fuel name allocName pointer kind s values final :
 lookup p name=Some(vgFunction allocName)->
 invoke p(exec p fuel)name[pointer;kind]s=Ok(values,final)->
 exists k allocation allocated signal last,
 fuel=Datatypes.S k/\
 invoke p(exec p k)allocName[W 6](State(heap s)(localsInit[pointer;kind]))=Ok(allocation,allocated)/\
 step p(exec p k)vgWrites(setLocs allocated[2%nat]allocation)=Ok(signal,last)/\
 values=retVal signal/\final=State(heap last)(locals s).
Proof.
 intros Lookup Run;destruct fuel as[|fuel].
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[vgFunction body exec vgBody step evalArgs evalE bind heap]in Run.
   match type of Run with
   |context[invoke p ?interpreter allocName[W 6]?start]=>
    change interpreter with(exec p fuel)in Run;
    destruct(invoke p(exec p fuel)allocName[W 6]start)as[[allocation allocated]|error]eqn:Allocate;
    cbn[bind]in Run;[|discriminate]
   end.
   match type of Run with
   |context[step p ?interpreter vgWrites ?start]=>
    change interpreter with(exec p fuel)in Run;
    destruct(step p(exec p fuel)vgWrites start)as[[signal last]|error]eqn:Writes;
    cbn[bind]in Run;[|discriminate]
   end.
   injection Run as Values Final.
   exists fuel,allocation,allocated,signal,last.
   repeat split;first[assumption|reflexivity|exact(eq_sym Values)|exact(eq_sym Final)].
Qed.
Theorem loaded p initFuel initName initArgs table input pins mode modeValue initialLocals initValues
 fuel name allocName pointer kind s values final :
 abiTabOk table=true ->
 invoke p(exec p initFuel)initName initArgs
  (State(setGlobal(initialHeap table input pins)mode modeValue)initialLocals)=Ok(initValues,s)->
 lookup p name=Some(vgFunction allocName)->lookup p allocName=Some allocFunction ->
 invoke p(exec p fuel)name[pointer;kind]s=Ok(values,final)->
 exists k base allocated signal last,
 fuel=Datatypes.S k/\Outcome(heap s)(W 6)base(heap allocated)/\
 locals allocated=localsInit[pointer;kind]/\
 step p(exec p k)vgWrites(setLocs allocated[2%nat][base])=Ok(signal,last)/\
 values=retVal signal/\final=State(heap last)(locals s).
Proof.
 intros Checked Initialized Lookup AllocLookup Run.
 pose proof(loaded_call_pool table input pins mode modeValue p initFuel initName initArgs
  initialLocals initValues s Checked Initialized)as Small.
 destruct(execution p fuel name allocName pointer kind s values final Lookup Run)
  as(k & allocation & allocated & signal & last & Fuel & Allocate & Writes & Values & Final).
 destruct(AguaLErecAllocMeaning.meaning p k allocName(State(heap s)(localsInit[pointer;kind]))
  (W 6)allocation allocated AllocLookup Small Allocate)as[Locals[base[Allocation Meaning]]].
 rewrite Allocation in Writes.
 exists k,base,allocated,signal,last.
 split;[exact Fuel|split;[exact Meaning|split;[exact Locals|split;[exact Writes|split;assumption]]]].
Qed.
End AguaLErecVgEntry.
Print Assumptions AguaLErecVgEntry.loaded.
