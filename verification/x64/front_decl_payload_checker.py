#!/usr/bin/env python3
"""Bind original declaration payload extraction and exact read-only closure."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA
from front_parameter_frame_checker import children
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLReadOnlyCalls AguaLFrontDeclMemberPayloadCode AguaLFrontDeclObjectPayloadCode
 AguaLFrontDeclMemberList AguaLFrontDeclMemberNatural AguaLFrontDeclMemberShape AguaLFrontDeclPointerState AguaLFrontDeclObjectPointer AguaLFrontDeclObjectPointerLoop AguaLFrontNatListTotal AguaLFrontSlotNatCode AguaLFrontReadNatValue
 AguaLFrontSourceConstantPayload AguaCheckerSourceProgram AguaCheckerFrontDecimalLeaves AguaCheckerFrontSubValues
 AguaCheckerFrontSlotNat AguaCheckerFrontReadNatCode @PARTS@.
Import ListNotations X64Words AguaL AguaLReadOnlyCalls AguaLFrontDeclMemberPayloadCode AguaLFrontDeclObjectPayloadCode
 AguaLFrontDeclMemberList AguaLFrontDeclMemberNatural AguaLFrontDeclMemberShape AguaLFrontDeclPointerState AguaLFrontDeclObjectPointer AguaLFrontDeclObjectPointerLoop AguaLFrontNatListTotal AguaLFrontSlotNatCode AguaLFrontReadNatValue
 AguaLFrontSourceConstantPayload.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerDeclarationReaderNames:=[@NAMES@].
Definition checkerDeclarationReaderCalls name:=existsb(String.eqb name)checkerDeclarationReaderNames.
Theorem checker_declaration_readers_safe:readOnlyProgramb checkerDeclarationReaderCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_d_member_definition:AguaCheckerSourceFn@MEMBER@=exactDeclMemberPayload.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_rec_decl_obj_definition:AguaCheckerSourceFn@OBJECT@=exactDeclObjectPayload.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_d_member_lookup:lookup AguaCheckerSourceProgram "d_member"=Some exactDeclMemberPayload.
Proof. rewrite <-checker_d_member_definition;vm_compute;reflexivity. Qed.
Theorem checker_rec_decl_obj_lookup:lookup AguaCheckerSourceProgram "rec_decl_obj"=Some exactDeclObjectPayload.
Proof. rewrite <-checker_rec_decl_obj_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_declaration_reader_state name fuel args s returned final:
 In name checkerDeclarationReaderNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(returned,final)->final=s.
Proof.
 intros Member Run;apply(read_only_call checkerDeclarationReaderCalls AguaCheckerSourceProgram fuel name args s returned final).
 - apply read_only_program_closed;exact checker_declaration_readers_safe.
 - unfold checkerDeclarationReaderCalls;apply existsb_exists;exists name;split;[exact Member|apply String.eqb_refl].
 - exact Run.
Qed.
Theorem checker_d_member_parameters_pointer fuel s position start n ps ty value hint height flags returned final:
 (Z.of_nat(List.length(bytes(heap s)243))<wordModulus)%Z->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [position;W 31;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 hd(W 0)returned<>W 0->exists ids,ListPointer(heap final)start ids.
Proof.
 apply decl_member_parameters_pointer;[exact checker_d_member_lookup|exact checker_nat_list_lookup|
 exact checker_num_end_lookup|exact checker_skip_digits_lookup].
Qed.
Theorem checker_d_member_natural fuel s position key start n ps ty value hint height flags returned final:
 (key=W 34\/key=W 61\/key=W 65)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [position;key;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 final=s /\returned=declNaturalResult key(slotNatValue(heap s)position start)
 (readNatValue(heap s)start(slotNatValue(heap s)position start))n ps ty value hint height flags.
Proof.
 apply decl_member_natural;[exact checker_d_member_lookup|exact checker_slot_nat_lookup|exact checker_num_end_lookup|
 exact checker_skip_digits_lookup|exact checker_read_nat_lookup].
Qed.
Theorem checker_d_member_shape fuel s position key start n ps ty value hint height flags returned final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"d_member"
 [position;key;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 List.length returned=8%nat /\(nth 2 returned(W 0)=ps\/key=W 31/\nth 2 returned(W 0)=start).
Proof. apply decl_member_shape;exact checker_d_member_lookup. Qed.
Theorem checker_declaration_payload_lookups:DeclPayloadLookups checkerDeclarationReaderCalls AguaCheckerSourceProgram.
Proof.
 constructor.
 - apply read_only_program_closed;exact checker_declaration_readers_safe.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - exact checker_d_member_lookup.
 - exact checker_nat_list_lookup.
 - exact checker_num_end_lookup.
 - exact checker_skip_digits_lookup.
Qed.
Theorem checker_rec_decl_obj_pointer fuel s start values final:
 (Z.of_nat(List.length(bytes(heap s)243))<wordModulus)%Z->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rec_decl_obj"[start]s=Ok(values,final)->
 final=s /\DeclPointerState(heap final)(nth 2 values(W 0)).
Proof.
 apply decl_object_pointer with(calls:=checkerDeclarationReaderCalls);
 [exact checker_declaration_payload_lookups|exact checker_rec_decl_obj_lookup].
Qed.
Theorem checker_rec_decl_obj_nonzero_pointer fuel s start values final:
 (Z.of_nat(List.length(bytes(heap s)243))<wordModulus)%Z->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rec_decl_obj"[start]s=Ok(values,final)->
 nth 2 values(W 0)<>W 0->exists ids,ListPointer(heap final)(nth 2 values(W 0))ids.
Proof.
 apply decl_object_nonzero_pointer with(calls:=checkerDeclarationReaderCalls);
 [exact checker_declaration_payload_lookups|exact checker_rec_decl_obj_lookup].
Qed.
Print Assumptions checker_rec_decl_obj_pointer.
Print Assumptions checker_rec_decl_obj_nonzero_pointer.
Print Assumptions checker_declaration_reader_state.
Print Assumptions checker_d_member_parameters_pointer.
Print Assumptions checker_d_member_natural.
'''
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
    _,functions=read_program(source);bodies={n:b for n,_,_,b in functions};indices={n:i for i,(n,_,_,_)in enumerate(functions)}
    selected,pending={'rec_decl_line'},['rec_decl_line']
    while pending:
        for name in children(bodies[pending.pop()]):
            if name not in selected:selected.add(name);pending.append(name)
    assert {'rec_decl_obj','d_member'}<=selected
    parts=' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({indices[n]//32 for n in ['rec_decl_obj','d_member']}))
    text=TEXT.replace('@PARTS@',parts).replace('@NAMES@',';'.join('"'+n+'"'for n in sorted(selected)))
    text=text.replace('@MEMBER@',f'{indices["d_member"]:04d}').replace('@OBJECT@',f'{indices["rec_decl_obj"]:04d}')
    a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontDeclPayload.v').write_text(text)
    print(f'Generated {len(selected)} checked read-only declaration functions and actual payload extraction.')
if __name__=='__main__':main()
