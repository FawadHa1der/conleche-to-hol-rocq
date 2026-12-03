(** Source-only follow-up outside accepted5541. The actual installer, rather
    than a callee contract, supplies both allocated records. Header/guards/
    environment preservation derives old-record ownership. Only the internal
    initialized capacity invariant is threaded through actual calls. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLInvokeCallerFrame.
From ConLeche Require Import AguaLErecAlloc.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaLDlpCopy.
From ConLeche Require Import AguaLErecInitializedPool.
From ConLeche Require Import AguaLErecCiCode.
From ConLeche Require Import AguaLErecCiReadback.
From ConLeche Require Import AguaLErecVgCode.
From ConLeche Require Import AguaLErecVgRecordReadback.
From ConLeche Require Import AguaLErecStoredFields.
From ConLeche Require Import AguaLErecPreserved.
From ConLeche Require Import AguaLErecProtection.
From ConLeche Require Import AguaLErecProtectionCalls.
From ConLeche Require Import AguaLInstallValueCode.
From ConLeche Require Import AguaLInstallValueGuard.
From ConLeche Require Import AguaLInstallValueEntry.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLInvokeCallerFrame
 AguaLErecAlloc AguaLErecAllocMeaning AguaLDlpCopy AguaLErecInitializedPool
 AguaLErecCiCode AguaLErecVgCode AguaLErecStoredFields AguaLErecPreserved
 AguaLErecProtection AguaLErecProtectionCalls AguaLInstallValueCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallValueRecordReadback.
Local Opaque U W add readWord invoke.
Theorem pool calls p fuel name ciName headerName guardName pushName groupName allocName copyName
 index view ciKind vgKind s values final:
 PoolSmall(heap s)->
 lookup p name=Some(ivFunction ciName headerName guardName pushName groupName)->
 lookup p ciName=Some(ciFunction allocName copyName)->
 lookup p groupName=Some(vgFunction allocName)->
 lookup p allocName=Some allocFunction->lookup p copyName=Some(copyFunction copyName)->
 Closed calls p->calls headerName=true->calls guardName=true->calls pushName=true->
 invoke p(exec p fuel)name[index;view;ciKind;vgKind]s=Ok(values,final)->
 exists lo amount base pointer groupBase newView,
 lo=readWord(heap s)(tier0 67)(add(W 3)(mul(W 8)index))/\
 amount=readWord(heap s)(tier0 67)(add(W 4)(mul(W 8)index))/\
 base=readWord(heap s)(tier0 1)(W 129)/\
 U pointer=U base+U amount/\U groupBase=U pointer+8/\
 values=[newView;groupBase]/\
 recordWords(heap final)pointer 8=constantFields(heap s)index ciKind base amount/\
 recordWords(heap final)groupBase 6=valueGroupFields(heap s)index vgKind base amount/\
 U(readWord(heap final)(tier0 1)(W 129))=U groupBase+6.
Proof.
 intros Small Lookup CILookup GroupLookup AllocLookup CopyLookup Closure HeaderSafe GuardSafe PushSafe Run.
 destruct(AguaLInstallValueEntry.execution p fuel name ciName headerName guardName pushName groupName
  index view ciKind vgKind s values final Lookup Run)
  as(k & ciValues & first & headerValues & second & guarded & pushValues & fourth & groupValues & fifth &
   Fuel & CI & Header & Guard & Push & Group & Values & Final).
 pose proof(invoke_caller_frame p(exec p k)ciName[index;ciKind]
  (AguaLInstallValueEntry.entry s index view ciKind vgKind)s ciValues first eq_refl CI)as CIOuter.
 destruct(AguaLErecCiReadback.pool p k ciName allocName copyName index ciKind
  s ciValues(State(heap first)(locals s))Small CILookup AllocLookup CopyLookup CIOuter)
  as(lo & amount & base & pointer & Lo & Amount & Base & CIValues & Pointer & NoWrap & CIFields & Top & Earlier).
 cbn[heap]in CIFields,Top.
 pose proof(protected_call calls p k headerName _ _ headerValues second Closure HeaderSafe Header)as HeaderFrame.
 pose proof(AguaLInstallValueGuard.frame calls p k guardName _ Normal guarded Closure GuardSafe Guard)as GuardFrame.
 pose proof(protected_call calls p k pushName _ guarded pushValues fourth Closure PushSafe Push)as PushFrame.
 cbn[setLocs setLoc heap]in HeaderFrame,GuardFrame.
 assert(Frame:ErecPreserved(heap first)(heap fourth)).
 { eapply AguaLErecPreserved.trans;[exact HeaderFrame|].
   eapply AguaLErecPreserved.trans;[exact GuardFrame|exact PushFrame]. }
 assert(Owned:U pointer+8<=U(readWord(heap fourth)(tier0 1)(W 129))).
 { rewrite(erec_top _ _ Frame),Top;lia. }
 pose proof(call_pool p k ciName[index;ciKind]s ciValues(State(heap first)(locals s))CIOuter Small)as FirstSmall.
 assert(GroupSmall:PoolSmall(heap(setLocs fourth[6%nat]pushValues))).
 { unfold PoolSmall in *;cbn[setLocs setLoc heap]in *;rewrite(erec_words _ _ Frame);exact FirstSmall. }
 rewrite CIValues in Group;cbn[hd]in Group.
 destruct(AguaLErecVgRecordReadback.meaning p k groupName allocName pointer vgKind
  (setLocs fourth[6%nat]pushValues)groupValues fifth GroupSmall GroupLookup AllocLookup Owned Group)
  as(groupBase & GroupBase & GroupValues & GroupSmallWord & GroupFields & GroupTop & GroupPrefix).
 cbn[setLocs setLoc heap]in GroupBase,GroupFields,GroupPrefix.
 assert(GroupAt:U groupBase=U pointer+8).
 { rewrite GroupBase,(erec_top _ _ Frame);exact Top. }
 exists lo,amount,base,pointer,groupBase,(hd(W 0)pushValues).
 split;[exact Lo|split;[exact Amount|split;[exact Base|split;[exact Pointer|split;[exact GroupAt|]]]]].
 split;[rewrite Values,GroupValues;reflexivity|split;[|split]].
 - rewrite Final;cbn[heap].
   transitivity(recordWords(heap first)pointer 8);[|exact CIFields].
   apply record_frame;[exact NoWrap|].
   intros query Bound;rewrite(GroupPrefix query ltac:(rewrite GroupAt;exact Bound));exact(reads _ _ Frame query).
 - rewrite Final;cbn[heap];rewrite GroupFields,(group_frame _ _ _ _ (reads _ _ Frame)).
   exact(group_from_constant(heap s)(heap first)pointer index ciKind vgKind base amount CIFields).
 - rewrite Final;exact GroupTop.
Qed.
End AguaLInstallValueRecordReadback.
Print Assumptions AguaLInstallValueRecordReadback.pool.
