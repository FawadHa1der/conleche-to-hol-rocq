(** Source-only draft: actual installation supplies the nested calls and
    the static footprint supplies their frame. The old-record bound for
    value-group readback is a conclusion, not an input premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLAbiLayout.
From ConLeche Require Import AguaLAbiInitialHeap.
From ConLeche Require Import AguaLInvokeCallerFrame.
From ConLeche Require Import AguaLErecAlloc.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaLDlpCopy.
From ConLeche Require Import AguaLDlpCopyWords.
From ConLeche Require Import AguaLErecInitializedPool.
From ConLeche Require Import AguaLErecCiCode.
From ConLeche Require Import AguaLErecCiWrites.
From ConLeche Require Import AguaLErecCiMeaning.
From ConLeche Require Import AguaLErecVgCode.
From ConLeche Require Import AguaLErecVgReadback.
From ConLeche Require Import AguaLErecVgPool.
From ConLeche Require Import AguaLErecPreserved.
From ConLeche Require Import AguaLErecProtection.
From ConLeche Require Import AguaLErecProtectionCalls.
From ConLeche Require Import AguaLInstallValueCode.
From ConLeche Require Import AguaLInstallValueGuard.
From ConLeche Require Import AguaLInstallValueEntry.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLAbiLayout AguaLAbiInitialHeap
 AguaLInvokeCallerFrame AguaLErecAlloc AguaLErecAllocMeaning AguaLDlpCopy AguaLDlpCopyWords
 AguaLErecInitializedPool AguaLErecCiCode AguaLErecCiWrites AguaLErecVgCode AguaLErecVgReadback
 AguaLErecPreserved AguaLErecProtection AguaLErecProtectionCalls AguaLInstallValueCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallValueOwned.
Local Opaque U W add readWord allocated frozenMemory invoke.
Theorem loaded calls p initFuel initName initArgs table input pins mode modeValue initialLocals initValues
 fuel name ciName headerName guardName pushName groupName allocName copyName
 index view ciKind vgKind s values final:
 abiTabOk table=true->
 invoke p(exec p initFuel)initName initArgs
  (State(setGlobal(initialHeap table input pins)mode modeValue)initialLocals)=Ok(initValues,s)->
 lookup p name=Some(ivFunction ciName headerName guardName pushName groupName)->
 lookup p ciName=Some(ciFunction allocName copyName)->
 lookup p groupName=Some(vgFunction allocName)->
 lookup p allocName=Some allocFunction->lookup p copyName=Some(copyFunction copyName)->
 Closed calls p->calls headerName=true->calls guardName=true->calls pushName=true->
 invoke p(exec p fuel)name[index;view;ciKind;vgKind]s=Ok(values,final)->
 exists lo amount base pointer copiedMemory recordHeap beforeGroup groupBase newView,
 lo=readWord(heap s)(tier0 67)(add(W 3)(mul(W 8)index))/\
 amount=readWord(heap s)(tier0 67)(add(W 4)(mul(W 8)index))/\
 base=readWord(heap s)(tier0 1)(W 129)/\
 copiedMemory=writeWords(allocated(heap s)base amount)base
  (sourceWords(heap s)(add(W 1)lo)(Z.to_nat(U amount)))/\
 recordHeap=ciMemory(allocated copiedMemory pointer(W 8))pointer index ciKind base amount/\
 U pointer=U base+U amount/\
 ErecPreserved recordHeap beforeGroup/\
 groupBase=readWord beforeGroup(tier0 1)(W 129)/\U groupBase=U pointer+8/\
 values=[newView;groupBase]/\
 heap final=frozenMemory(allocated beforeGroup groupBase(W 6))groupBase pointer vgKind/\
 U(readWord(heap final)(tier0 1)(W 129))=U groupBase+6/\
 (forall query,U query<U pointer+8->readWord(heap final)(tier0 136)query=readWord recordHeap(tier0 136)query).
Proof.
 intros Checked Initialized Lookup CILookup GroupLookup AllocLookup CopyLookup Closure HeaderSafe GuardSafe PushSafe Run.
 destruct(AguaLInstallValueEntry.execution p fuel name ciName headerName guardName pushName groupName
  index view ciKind vgKind s values final Lookup Run)
  as(k & ciValues & first & headerValues & second & guarded & pushValues & fourth & groupValues & fifth &
   Fuel & CI & Header & Guard & Push & Group & Values & Final).
 pose proof(invoke_caller_frame p(exec p k)ciName[index;ciKind]
  (AguaLInstallValueEntry.entry s index view ciKind vgKind)s ciValues first eq_refl CI)as CIOuter.
 destruct(AguaLErecCiMeaning.loaded p initFuel initName initArgs table input pins mode modeValue initialLocals initValues
  k ciName allocName copyName index ciKind s ciValues(State(heap first)(locals s))
  Checked Initialized CILookup AllocLookup CopyLookup CIOuter)
  as(lo & amount & base & pointer & copiedMemory & Lo & Amount & Base & CIValues & Copied & Record & Pointer & Room & Top & Earlier).
 cbn[heap]in Record,Top,Earlier.
 pose proof(protected_call calls p k headerName _ _ headerValues second Closure HeaderSafe Header)as HeaderFrame.
 pose proof(AguaLInstallValueGuard.frame calls p k guardName _ Normal guarded Closure GuardSafe Guard)as GuardFrame.
 pose proof(protected_call calls p k pushName _ guarded pushValues fourth Closure PushSafe Push)as PushFrame.
 cbn[setLocs setLoc heap]in HeaderFrame,GuardFrame.
 assert(Frame:ErecPreserved(heap first)(heap fourth)).
 { eapply AguaLErecPreserved.trans;[exact HeaderFrame|].
   eapply AguaLErecPreserved.trans;[exact GuardFrame|exact PushFrame]. }
 assert(Owned:U pointer+8<=U(readWord(heap fourth)(tier0 1)(W 129))).
 { rewrite(erec_top _ _ Frame),Top;lia. }
 pose proof(loaded_call_pool table input pins mode modeValue p initFuel initName initArgs
  initialLocals initValues s Checked Initialized)as Small.
 pose proof(call_pool p k ciName[index;ciKind]s ciValues(State(heap first)(locals s))CIOuter Small)as FirstSmall.
 assert(GroupSmall:PoolSmall(heap(setLocs fourth[6%nat]pushValues))).
 { unfold PoolSmall in *;cbn[setLocs setLoc heap]in *;rewrite(erec_words _ _ Frame);exact FirstSmall. }
 rewrite CIValues in Group;cbn[hd]in Group.
 destruct(AguaLErecVgPool.meaning p k groupName allocName pointer vgKind
  (setLocs fourth[6%nat]pushValues)groupValues fifth GroupSmall GroupLookup AllocLookup Owned Group)
  as(groupBase & GroupBase & GroupValues & GroupRoom & GroupHeap & GroupTop & GroupPrefix).
 cbn[setLocs setLoc heap]in GroupBase,GroupHeap,GroupPrefix.
 assert(GroupAt:U groupBase=U pointer+8).
 { rewrite GroupBase,(erec_top _ _ Frame);exact Top. }
 exists lo,amount,base,pointer,copiedMemory,(heap first),(heap fourth),groupBase,(hd(W 0)pushValues).
 split;[exact Lo|split;[exact Amount|split;[exact Base|split;[exact Copied|split;[exact Record|]]]]].
 split;[exact Pointer|split;[exact Frame|split;[exact GroupBase|split;[exact GroupAt|]]]].
 split;[rewrite Values,GroupValues;reflexivity|split;[rewrite Final;exact GroupHeap|split]].
 - rewrite Final;exact GroupTop.
 - intros query Bound;rewrite Final;cbn[heap];rewrite(GroupPrefix query ltac:(rewrite GroupAt;exact Bound)).
   exact(reads _ _ Frame query).
Qed.
End AguaLInstallValueOwned.
Print Assumptions AguaLInstallValueOwned.loaded.
