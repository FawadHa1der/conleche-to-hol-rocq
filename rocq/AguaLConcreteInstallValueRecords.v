(** Source-only follow-up. All concrete lookup and complete static-call
    closure premises are supplied by the already checked original program.
    No new program binding or invocation correctness assumption is added. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaLErecStoredFields.
From ConLeche Require Import AguaLErecCiWrites.
From ConLeche Require Import AguaCheckerSourceProgram.
From ConLeche Require Import AguaCheckerErecAlloc.
From ConLeche Require Import AguaCheckerDlpCopy.
From ConLeche Require Import AguaCheckerErecCi.
From ConLeche Require Import AguaCheckerErecVg.
From ConLeche Require Import AguaCheckerErecProtection.
From ConLeche Require Import AguaCheckerInstallValueOwned.
From ConLeche Require Import AguaLInstallValueRecordReadback.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLErecAllocMeaning
 AguaLErecStoredFields AguaLErecCiWrites.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLConcreteInstallValueRecords.
Local Opaque AguaCheckerSourceProgram exec invoke U W checker_erec_protected_calls.
Definition Records before after index ciKind vgKind (newView:word) groupBase:=
 exists lo amount base pointer,
 lo=readWord before(tier0 67)(add(W 3)(mul(W 8)index))/\
 amount=readWord before(tier0 67)(add(W 4)(mul(W 8)index))/\
 base=readWord before(tier0 1)(W 129)/\
 U pointer=U base+U amount/\U groupBase=U pointer+8/\
 recordWords after pointer 8=constantFields before index ciKind base amount/\
 recordWords after groupBase 6=valueGroupFields before index vgKind base amount/\
 U(readWord after(tier0 1)(W 129))=U groupBase+6.
Theorem pool fuel index view ciKind vgKind s values final:
 PoolSmall(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_value"
  [index;view;ciKind;vgKind]s=Ok(values,final)->
 exists newView groupBase,values=[newView;groupBase]/\
 Records(heap s)(heap final)index ciKind vgKind newView groupBase.
Proof.
 intros Small Run.
 destruct(AguaLInstallValueRecordReadback.pool checker_erec_protected_calls AguaCheckerSourceProgram
  fuel "install_value" "erec_ci" "install_header" "install_value_guards" "env_push" "erec_vg" "erec_alloc" "dlp_copy"
  index view ciKind vgKind s values final Small checker_install_value_lookup
  checker_erec_ci_lookup checker_erec_vg_lookup checker_erec_alloc_lookup checker_dlp_copy_lookup
  checker_erec_protected_closed checker_erec_protected_install_header
  checker_erec_protected_install_value_guards checker_erec_protected_env_push Run)
  as(lo & amount & base & pointer & groupBase & newView & Lo & Amount & Base & Pointer & Group & Values & Constant & GroupFields & Top).
 exists newView,groupBase;split;[exact Values|].
 exists lo,amount,base,pointer;repeat split;assumption.
Qed.
End AguaLConcreteInstallValueRecords.
Print Assumptions AguaLConcreteInstallValueRecords.pool.
