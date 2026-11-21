#!/usr/bin/env python3
"""Connect actual declaration member calls to the strict typed core state."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL Scan ScanTypes AguaLFrontInputList
 AguaLFrontDeclCorePayload AguaLFrontDeclCoreUpdates AguaLFrontDeclCoreFields
 AguaLFrontDeclMemberNatural AguaLFrontDeclMemberCoreFrame AguaLFrontDeclNaturalSource AguaLFrontDeclMemberBool AguaLFrontDeclMemberTextCalls
 AguaLArenaHandleBitOps AguaLFrontKeyOracle AguaLFrontSourceScanStringReadout AguaLFrontSourceSubEnd
 AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload AguaLFrontSlotNatCode AguaLFrontReadNatValue
 AguaCheckerSourceProgram AguaCheckerFrontDeclPayload AguaCheckerFrontDeclSourceFields
 ScanCursorResult ScanCursorObject ScanCursorObjectReaders ScanCursorNatList ScanCursorHints ScanFastString.
Import ListNotations X64Words AguaL ScanTypes AguaLFrontInputList
 AguaLFrontDeclCorePayload AguaLFrontDeclCoreUpdates AguaLFrontDeclCoreFields
 AguaLFrontDeclMemberNatural AguaLFrontDeclMemberCoreFrame AguaLFrontDeclNaturalSource AguaLFrontDeclMemberBool AguaLFrontDeclMemberTextCalls
 AguaLArenaHandleBitOps AguaLFrontKeyOracle AguaLFrontSourceScanStringReadout AguaLFrontSourceSubEnd
 AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload AguaLFrontSlotNatCode AguaLFrontReadNatValue ScanCursorResult ScanCursorObject.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Definition checkerCoreNatural field w core:=match field with
 |DeclNameField=>coreName w core|DeclTypeField=>coreType w core|DeclValueField=>coreValue w core end.
Definition checkerSourceNatural field n source:=match field with
 |DeclNameField=>Scan.set_declCV(Scan.set_cvName n(Scan.declCV source))source
 |DeclTypeField=>Scan.set_declCV(Scan.set_cvType n(Scan.declCV source))source
 |DeclValueField=>Scan.set_declValue n source end.
Theorem checker_d_member_natural_core fuel field s position index number ending core hint height flags returned final bit seen mask source:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 (position<index<=List.length(frontInput(heap s)))%nat->
 Nat.land mask bit=0%nat->DeclCorePayload(heap s)bit seen core source->
 ScanCursorObjectReaders.natural(frontInput(heap s))index=Success number ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [W(Z.of_nat position);checkerDeclNaturalKey field;W(Z.of_nat index);declCoreName core;declCoreParams core;declCoreType core;declCoreValue core;hint;height;flags]s=Ok(returned,final)->
 final=s/\hd(W 0)returned=W(Z.of_nat ending)/\
 DeclCorePayload(heap final)bit(Nat.lor seen mask)(declCoreSlots returned)(checkerSourceNatural field number source).
Proof.
 intros Size Bounds Separate Related Reader Run.
 assert(Keys:checkerDeclNaturalKey field=W 34\/checkerDeclNaturalKey field=W 61\/checkerDeclNaturalKey field=W 65)
 by(destruct field;simpl;auto).
 destruct(checker_d_member_natural fuel s(W(Z.of_nat position))(checkerDeclNaturalKey field)(W(Z.of_nat index))
 (declCoreName core)(declCoreParams core)(declCoreType core)(declCoreValue core)hint height flags returned final Keys Run)
 as[Final Returned].
 pose proof(declaration_natural_endpoint(heap s)position index number ending Size Bounds Reader)as End.
 pose proof(declaration_natural_payload(heap s)position index number ending Size Bounds Reader)as Payload.
 rewrite End in Returned,Payload;subst final returned.
 split;[reflexivity|].
 destruct field;cbn[checkerDeclNaturalKey declNaturalResult checkerSourceNatural];
 change(eqb(W 34)(W 34))with true||idtac;
 change(eqb(W 61)(W 34))with false||idtac;
 change(eqb(W 61)(W 61))with true||idtac;
 change(eqb(W 65)(W 34))with false||idtac;
 change(eqb(W 65)(W 61))with false||idtac;
 cbn[hd nth declCoreSlots].
 all:split;[reflexivity|].
 - apply decl_core_name;assumption.
 - apply decl_core_type;assumption.
 - apply decl_core_value;assumption.
Qed.
Theorem checker_d_member_unchanged_core fuel s position key start core hint height flags returned final:
 key<>W 34->key<>W 61->key<>W 65->key<>W 31->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [position;key;start;declCoreName core;declCoreParams core;declCoreType core;declCoreValue core;hint;height;flags]s=Ok(returned,final)->
 declCoreSlots returned=core.
Proof.
 intros Name TypeValue Value Params Run.
 destruct(decl_member_core_unchanged AguaCheckerSourceProgram fuel "d_member"s position key start
 (declCoreName core)(declCoreParams core)(declCoreType core)(declCoreValue core)hint height flags returned final
 checker_d_member_lookup Name TypeValue Value Run)as[N[T V]].
 pose proof(decl_member_parameter_frame AguaCheckerSourceProgram fuel "d_member"s position key start
 (declCoreName core)(declCoreParams core)(declCoreType core)(declCoreValue core)hint height flags returned final
 checker_d_member_lookup Params Run)as P.
 apply core_slots_equal;assumption.
Qed.
Definition CoreFieldMask bit mask field:=match field with
 |CoreParams=>mask=bit|_=>Nat.land mask bit=0%nat end.
Theorem checker_d_member_source_core fuel field s position index ending core hint height flags returned final bit seen mask source next:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (position<index<=List.length(frontInput(heap s)))%nat->
 CoreFieldMask bit mask field->DeclCorePayload(heap s)bit seen core source->
 read(coreFieldSlot mask field)(frontInput(heap s))index source=Success next ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [W(Z.of_nat position);W(Z.of_nat(keyCode(coreFieldKey field)));W(Z.of_nat index);
  declCoreName core;declCoreParams core;declCoreType core;declCoreValue core;hint;height;flags]s=Ok(returned,final)->
 final=s/\hd(W 0)returned=W(Z.of_nat ending)/\
 DeclCorePayload(heap final)bit(Nat.lor seen mask)(declCoreSlots returned)next.
Proof.
 intros Size Bounds Separate Related Read Run.
 assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))
 by(unfold frontInput;apply length_map).
 assert(Index:Z.to_nat(U(W(Z.of_nat index)))=index).
 { rewrite word_constant_value by lia;apply Nat2Z.id. }
 destruct field;cbn[coreFieldSlot read slotOf ScanCursorObjectReaders.slotDrop]in Read;
  cbn[coreFieldKey keyCode]in Run;cbn[CoreFieldMask]in Separate.
 - destruct(ScanCursorObjectReaders.natural(frontInput(heap s))index)as[number endpoint|tag bad]eqn:Reader;
   cbn[mapResult]in Read;[|discriminate];injection Read as Next End;subst next ending.
   exact(checker_d_member_natural_core fuel DeclNameField s position index number endpoint core hint height flags returned final
    bit seen mask source ltac:(lia)Bounds Separate Related Reader Run).
 - destruct(ScanCursorObjectReaders.natural(frontInput(heap s))index)as[number endpoint|tag bad]eqn:Reader;
   cbn[mapResult]in Read;[|discriminate];injection Read as Next End;subst next ending.
   exact(checker_d_member_natural_core fuel DeclTypeField s position index number endpoint core hint height flags returned final
    bit seen mask source ltac:(lia)Bounds Separate Related Reader Run).
 - destruct(ScanCursorObjectReaders.natural(frontInput(heap s))index)as[number endpoint|tag bad]eqn:Reader;
   cbn[mapResult]in Read;[|discriminate];injection Read as Next End;subst next ending.
   exact(checker_d_member_natural_core fuel DeclValueField s position index number endpoint core hint height flags returned final
    bit seen mask source ltac:(lia)Bounds Separate Related Reader Run).
 - destruct(ScanCursorNatList.scanNatList(frontInput(heap s))index)as[ids endpoint|tag bad]eqn:Reader;
   cbn[mapResult]in Read;[|discriminate];injection Read as Next End;subst next ending mask.
   destruct(checker_d_member_parameters_source fuel s(W(Z.of_nat position))(W(Z.of_nat index))
    (declCoreName core)(declCoreParams core)(declCoreType core)(declCoreValue core)hint height flags returned final ids endpoint
    ltac:(lia)ltac:(rewrite Index;exact Reader)Run)as[Final[Returned Pointer]].
   subst final returned;split;[reflexivity|split;[reflexivity|]].
   cbn[declCoreSlots nth];apply decl_core_params;assumption.
 - destruct(ScanCursorNatList.scanNatList(frontInput(heap s))index)as[ids endpoint|tag bad]eqn:Reader;
   cbn[mapResult]in Read;[|discriminate];injection Read as Next End;subst next ending.
   assert(Core:declCoreSlots returned=core).
   { eapply checker_d_member_unchanged_core.
     5:exact Run.
     all:vm_compute;discriminate. }
   destruct(checker_d_member_all_source fuel s(W(Z.of_nat position))(W(Z.of_nat index))
    (declCoreName core)(declCoreParams core)(declCoreType core)(declCoreValue core)hint height flags returned final ids endpoint
    ltac:(lia)ltac:(rewrite Index;exact Reader)Run)as[Final Returned].
   subst final;split;[reflexivity|split;[rewrite Returned;reflexivity|rewrite Core]].
   apply decl_core_other with(source:=source);assumption||reflexivity.
 - destruct(ScanCursorResult.scanBool(frontInput(heap s))index)as[flag endpoint|tag bad]eqn:Reader;
   cbn[mapResult]in Read;[|discriminate];injection Read as Next End;subst next ending.
   assert(Core:declCoreSlots returned=core).
   { eapply checker_d_member_unchanged_core.
     5:exact Run.
     all:vm_compute;discriminate. }
   destruct(checker_d_member_bool_source fuel s(W(Z.of_nat position))(W(Z.of_nat index))
    (declCoreName core)(declCoreParams core)(declCoreType core)(declCoreValue core)hint height flags returned final ltac:(lia)Run)
   as[Final Returned].
   unfold declBoolResult in Returned;rewrite Index,Reader in Returned.
   subst final;split;[reflexivity|split;[rewrite Returned;reflexivity|rewrite Core]].
   apply decl_core_other with(source:=source);assumption||reflexivity.
 - destruct(ScanCursorHints.scanHints(frontInput(heap s))index)as[hints endpoint|tag bad]eqn:Reader;
   cbn[mapResult]in Read;[|discriminate];injection Read as Next End;subst next ending.
   assert(Core:declCoreSlots returned=core).
   { eapply checker_d_member_unchanged_core.
     5:exact Run.
     all:vm_compute;discriminate. }
   destruct(checker_d_member_text_endpoint fuel TextHint s(W(Z.of_nat position))(W(Z.of_nat index))
    (declCoreName core)(declCoreParams core)(declCoreType core)(declCoreValue core)hint height flags returned final Size Run)
   as[Final Header].
   cbn[checkerDeclTextEnd]in Header;rewrite Index,Reader in Header;cbn[readerEnd]in Header.
   subst final;split;[reflexivity|split;[exact Header|rewrite Core]].
   apply decl_core_other with(source:=source);assumption||reflexivity.
 - destruct(ScanFastString.scanString(frontInput(heap s))index)as[text endpoint|tag bad]eqn:Reader;
   cbn[mapResult]in Read;[|discriminate];injection Read as Next End;subst next ending.
   assert(Core:declCoreSlots returned=core).
   { eapply checker_d_member_unchanged_core.
     5:exact Run.
     all:vm_compute;discriminate. }
   destruct(checker_d_member_text_endpoint fuel TextSafety s(W(Z.of_nat position))(W(Z.of_nat index))
    (declCoreName core)(declCoreParams core)(declCoreType core)(declCoreValue core)hint height flags returned final Size Run)
   as[Final Header].
   cbn[checkerDeclTextEnd]in Header;unfold sourceScanString in Header;rewrite Index,Reader in Header;cbn[stringReadout]in Header.
   subst final;split;[reflexivity|split;[exact Header|rewrite Core]].
   apply decl_core_other with(source:=source);assumption||reflexivity.
 - destruct(ScanFastString.scanString(frontInput(heap s))index)as[text endpoint|tag bad]eqn:Reader;
   cbn[mapResult]in Read;[|discriminate];injection Read as Next End;subst next ending.
   assert(Core:declCoreSlots returned=core).
   { eapply checker_d_member_unchanged_core.
     5:exact Run.
     all:vm_compute;discriminate. }
   destruct(checker_d_member_text_endpoint fuel TextQuotient s(W(Z.of_nat position))(W(Z.of_nat index))
    (declCoreName core)(declCoreParams core)(declCoreType core)(declCoreValue core)hint height flags returned final Size Run)
   as[Final Header].
   cbn[checkerDeclTextEnd]in Header;unfold sourceScanString in Header;rewrite Index,Reader in Header;cbn[stringReadout]in Header.
   subst final;split;[reflexivity|split;[exact Header|rewrite Core]].
   apply decl_core_other with(source:=source);assumption||reflexivity.
Qed.
Theorem checker_d_member_ordinary_core fuel kind key slot s position index ending core hint height flags returned final seen source next:
 ordinaryFields kind key=Some slot->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (position<index<=List.length(frontInput(heap s)))%nat->
 DeclCorePayload(heap s)(ordinaryParamBit kind)seen core source->
 read slot(frontInput(heap s))index source=Success next ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [W(Z.of_nat position);W(Z.of_nat(keyCode key));W(Z.of_nat index);
  declCoreName core;declCoreParams core;declCoreType core;declCoreValue core;hint;height;flags]s=Ok(returned,final)->
 final=s/\hd(W 0)returned=W(Z.of_nat ending)/\
 DeclCorePayload(heap final)(ordinaryParamBit kind)(Nat.lor seen(mask slot))(declCoreSlots returned)next.
Proof.
 intros Selected Size Bounds Related Read Run.
 destruct(ordinary_field_classification kind key slot Selected)as[field[Key[Slot Mask]]].
 rewrite Slot in Read;rewrite Key in Run.
 apply(checker_d_member_source_core fuel field s position index ending core hint height flags returned final
  (ordinaryParamBit kind)seen(mask slot)source next Size Bounds);try assumption.
Qed.
Print Assumptions checker_d_member_source_core.
Print Assumptions checker_d_member_ordinary_core.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontDeclCoreStep.v').write_text(TEXT)
 print('Generated actual declaration core source-state step proofs.')
if __name__=='__main__':main()
