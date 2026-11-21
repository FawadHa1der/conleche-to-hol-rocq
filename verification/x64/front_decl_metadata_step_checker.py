#!/usr/bin/env python3
"""Preserve complete ordinary declaration source metadata in every original field call."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL Scan ScanTypes AguaLFrontInputList AguaLArenaHandleBitOps
 AguaLFrontDeclCorePayload AguaLFrontDeclCoreFields AguaLFrontDeclMetadataPayload AguaLFrontDeclMetadataFields
 AguaLFrontDeclMemberMetadataFrame AguaLFrontDeclMemberBool AguaLFrontHintPayloadSource AguaLFrontDeclStringSource
 AguaLFrontKeyOracle ScanCursorResult ScanCursorObject ScanCursorObjectReaders ScanCursorNatList ScanCursorHints ScanFastString
 AguaCheckerSourceProgram AguaCheckerFrontDeclPayload AguaCheckerFrontDeclSourceFields
 AguaCheckerFrontHintPayload AguaCheckerFrontDeclString.
Import ListNotations X64Words AguaL ScanTypes AguaLFrontInputList AguaLArenaHandleBitOps
 AguaLFrontDeclCorePayload AguaLFrontDeclCoreFields AguaLFrontDeclMetadataPayload AguaLFrontDeclMetadataFields
 AguaLFrontDeclMemberMetadataFrame AguaLFrontDeclMemberBool AguaLFrontHintPayloadSource AguaLFrontDeclStringSource
 AguaLFrontKeyOracle ScanCursorResult ScanCursorObject.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_d_member_unchanged_metadata fuel s position key start core metadata returned final:
 key<>W 15->key<>W 26->key<>W 54->key<>W 28->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [position;key;start;declCoreName core;declCoreParams core;declCoreType core;declCoreValue core;
 declMetaHint metadata;declMetaHeight metadata;declMetaFlags metadata]s=Ok(returned,final)->
 declMetadataSlots returned=metadata.
Proof.
 intros Hints Unsafe Safety Quotient Run.
 destruct(decl_member_hint_frame AguaCheckerSourceProgram fuel "d_member"s position key start
  (declCoreName core)(declCoreParams core)(declCoreType core)(declCoreValue core)
  (declMetaHint metadata)(declMetaHeight metadata)(declMetaFlags metadata)returned final checker_d_member_lookup Hints Run)as[Hint Height].
 pose proof(decl_member_flag_frame AguaCheckerSourceProgram fuel "d_member"s position key start
  (declCoreName core)(declCoreParams core)(declCoreType core)(declCoreValue core)
  (declMetaHint metadata)(declMetaHeight metadata)(declMetaFlags metadata)returned final checker_d_member_lookup Unsafe Safety Quotient Run)as Flags.
 apply metadata_slots_equal;assumption.
Qed.
Theorem checker_d_member_source_metadata fuel kind field s position index ending core metadata returned final mask source next:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (position<index<=List.length(frontInput(heap s)))%nat->MetadataFieldKind kind field->
 DeclMetadataPayload kind metadata source->
 read(coreFieldSlot mask field)(frontInput(heap s))index source=Success next ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [W(Z.of_nat position);W(Z.of_nat(keyCode(coreFieldKey field)));W(Z.of_nat index);
 declCoreName core;declCoreParams core;declCoreType core;declCoreValue core;
 declMetaHint metadata;declMetaHeight metadata;declMetaFlags metadata]s=Ok(returned,final)->
 DeclMetadataPayload kind(declMetadataSlots returned)next.
Proof.
 intros Size Bounds Kind Related Read Run.
 assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
 assert(Index:Z.to_nat(U(W(Z.of_nat index)))=index)by(rewrite word_constant_value by lia;apply Nat2Z.id).
 destruct field;cbn[coreFieldSlot read slotOf ScanCursorObjectReaders.slotDrop]in Read;
 cbn[coreFieldKey keyCode]in Run;cbn[MetadataFieldKind]in Kind.
 - destruct(ScanCursorObjectReaders.natural(frontInput(heap s))index)as[number endpoint|tag bad]eqn:Reader;
   cbn[mapResult]in Read;[|discriminate];injection Read as Next End;subst next ending.
   assert(Slots:declMetadataSlots returned=metadata).
   { eapply checker_d_member_unchanged_metadata;[| | | |exact Run];vm_compute;discriminate. }
   rewrite Slots;eapply declaration_metadata_unchanged;try reflexivity;exact Related.
 - destruct(ScanCursorObjectReaders.natural(frontInput(heap s))index)as[number endpoint|tag bad]eqn:Reader;
   cbn[mapResult]in Read;[|discriminate];injection Read as Next End;subst next ending.
   assert(Slots:declMetadataSlots returned=metadata).
   { eapply checker_d_member_unchanged_metadata;[| | | |exact Run];vm_compute;discriminate. }
   rewrite Slots;eapply declaration_metadata_unchanged;try reflexivity;exact Related.
 - destruct(ScanCursorObjectReaders.natural(frontInput(heap s))index)as[number endpoint|tag bad]eqn:Reader;
   cbn[mapResult]in Read;[|discriminate];injection Read as Next End;subst next ending.
   assert(Slots:declMetadataSlots returned=metadata).
   { eapply checker_d_member_unchanged_metadata;[| | | |exact Run];vm_compute;discriminate. }
   rewrite Slots;eapply declaration_metadata_unchanged;try reflexivity;exact Related.
 - destruct(ScanCursorNatList.scanNatList(frontInput(heap s))index)as[ids endpoint|tag bad]eqn:Reader;
   cbn[mapResult]in Read;[|discriminate];injection Read as Next End;subst next ending.
   assert(Slots:declMetadataSlots returned=metadata).
   { eapply checker_d_member_unchanged_metadata;[| | | |exact Run];vm_compute;discriminate. }
   rewrite Slots;eapply declaration_metadata_unchanged;try reflexivity;exact Related.
 - destruct(ScanCursorNatList.scanNatList(frontInput(heap s))index)as[ids endpoint|tag bad]eqn:Reader;
   cbn[mapResult]in Read;[|discriminate];injection Read as Next End;subst next ending.
   assert(Slots:declMetadataSlots returned=metadata).
   { eapply checker_d_member_unchanged_metadata;[| | | |exact Run];vm_compute;discriminate. }
   rewrite Slots;exact Related.
 - destruct(ScanCursorResult.scanBool(frontInput(heap s))index)as[flag endpoint|tag bad]eqn:Reader;
   cbn[mapResult]in Read;[|discriminate];injection Read as Next End;subst next ending.
   destruct(checker_d_member_bool_source fuel s(W(Z.of_nat position))(W(Z.of_nat index))
    (declCoreName core)(declCoreParams core)(declCoreType core)(declCoreValue core)
    (declMetaHint metadata)(declMetaHeight metadata)(declMetaFlags metadata)returned final ltac:(lia)Run)as[_ Values].
   unfold declBoolResult in Values;rewrite Index,Reader in Values;rewrite Values;cbn[declMetadataSlots nth].
   apply declaration_metadata_unsafe;assumption.
 - subst kind;destruct(ScanCursorHints.scanHints(frontInput(heap s))index)as[hints endpoint|tag bad]eqn:Reader;
   cbn[mapResult]in Read;[|discriminate];injection Read as Next End;subst next ending.
   destruct(checker_d_member_hints_source fuel s(W(Z.of_nat position))index hints endpoint
    (declCoreName core)(declCoreParams core)(declCoreType core)(declCoreValue core)
    (declMetaHint metadata)(declMetaHeight metadata)(declMetaFlags metadata)returned final Size Reader Run)as[_[_ Payload]].
   pose proof(decl_member_flag_frame AguaCheckerSourceProgram fuel "d_member"s(W(Z.of_nat position))(W 15)(W(Z.of_nat index))
    (declCoreName core)(declCoreParams core)(declCoreType core)(declCoreValue core)
    (declMetaHint metadata)(declMetaHeight metadata)(declMetaFlags metadata)returned final checker_d_member_lookup
    ltac:(vm_compute;discriminate)ltac:(vm_compute;discriminate)ltac:(vm_compute;discriminate)Run)as Flags.
   assert(Slots:declMetadataSlots returned=metadataHints(nth 5 returned(W 0))(nth 6 returned(W 0))metadata).
   { apply metadata_slots_equal;cbn[metadataHints declMetaHint declMetaHeight declMetaFlags];assumption||reflexivity. }
   rewrite Slots;apply declaration_metadata_hints;assumption.
 - subst kind;destruct(ScanFastString.scanString(frontInput(heap s))index)as[text endpoint|tag bad]eqn:Reader;
   cbn[mapResult]in Read;[|discriminate];injection Read as Next End;subst next ending.
   destruct(decl_member_hint_frame AguaCheckerSourceProgram fuel "d_member"s(W(Z.of_nat position))(W 54)(W(Z.of_nat index))
    (declCoreName core)(declCoreParams core)(declCoreType core)(declCoreValue core)
    (declMetaHint metadata)(declMetaHeight metadata)(declMetaFlags metadata)returned final checker_d_member_lookup
    ltac:(vm_compute;discriminate)Run)as[Hint Height].
   assert(Slots:declMetadataSlots returned=metadataFlags(nth 7 returned(W 0))metadata).
   { apply metadata_slots_equal;cbn[metadataFlags declMetaHint declMetaHeight declMetaFlags];assumption||reflexivity. }
   rewrite Slots;apply declaration_metadata_safety;[exact Related|].
   eapply checker_d_member_safety_accepted;[exact Size|exact Reader|exact Run].
 - subst kind;destruct(ScanFastString.scanString(frontInput(heap s))index)as[text endpoint|tag bad]eqn:Reader;
   cbn[mapResult]in Read;[|discriminate];injection Read as Next End;subst next ending.
   destruct(decl_member_hint_frame AguaCheckerSourceProgram fuel "d_member"s(W(Z.of_nat position))(W 28)(W(Z.of_nat index))
    (declCoreName core)(declCoreParams core)(declCoreType core)(declCoreValue core)
    (declMetaHint metadata)(declMetaHeight metadata)(declMetaFlags metadata)returned final checker_d_member_lookup
    ltac:(vm_compute;discriminate)Run)as[Hint Height].
   assert(Slots:declMetadataSlots returned=metadataFlags(nth 7 returned(W 0))metadata).
   { apply metadata_slots_equal;cbn[metadataFlags declMetaHint declMetaHeight declMetaFlags];assumption||reflexivity. }
   rewrite Slots;apply declaration_metadata_quotient;[exact Related|].
   eapply checker_d_member_quotient_accepted;[exact Size|exact Reader|exact Run].
Qed.
Theorem checker_d_member_ordinary_metadata fuel kind key slot s position index ending core metadata returned final source next:
 ordinaryFields kind key=Some slot->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (position<index<=List.length(frontInput(heap s)))%nat->DeclMetadataPayload kind metadata source->
 read slot(frontInput(heap s))index source=Success next ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [W(Z.of_nat position);W(Z.of_nat(keyCode key));W(Z.of_nat index);
 declCoreName core;declCoreParams core;declCoreType core;declCoreValue core;
 declMetaHint metadata;declMetaHeight metadata;declMetaFlags metadata]s=Ok(returned,final)->
 DeclMetadataPayload kind(declMetadataSlots returned)next.
Proof.
 intros Selected Size Bounds Related Read Run.
 destruct(ordinary_field_classification kind key slot Selected)as[field[Key[Slot Mask]]].
 pose proof(ordinary_metadata_field_kind kind key slot field Selected Key)as Kind.
 rewrite Slot in Read;rewrite Key in Run.
 exact(checker_d_member_source_metadata fuel kind field s position index ending core metadata returned final(mask slot)source next
  Size Bounds Kind Related Read Run).
Qed.
Print Assumptions checker_d_member_source_metadata.
Print Assumptions checker_d_member_ordinary_metadata.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontDeclMetadataStep.v').write_text(TEXT)
 print('Generated actual declaration metadata source-state step proofs.')
if __name__=='__main__':main()
