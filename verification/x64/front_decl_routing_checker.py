#!/usr/bin/env python3
"""Connect original decl_val routing with the complete typed ordinary declaration object."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontDeclRoutingCode AguaLFrontDeclRoutingPayload AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource
 AguaLFrontDeclMetadataSource AguaLFrontDeclMemberNatural ScanTypes ScanCursorResult
 AguaCheckerSourceProgram AguaCheckerFrontDeclFullRecord @PARTS@.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontDeclRoutingCode AguaLFrontDeclRoutingPayload AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource
 AguaLFrontDeclMetadataSource AguaLFrontDeclMemberNatural ScanTypes ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_decl_tag_definition:AguaCheckerSourceFn@TAG@=exactDeclTag.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_decl_value_definition:AguaCheckerSourceFn@VALUE@=exactDeclValue.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_decl_tag_lookup:lookup AguaCheckerSourceProgram "decl_code"=Some exactDeclTag.
Proof. rewrite <-checker_decl_tag_definition;vm_compute;reflexivity. Qed.
Theorem checker_decl_value_lookup:lookup AguaCheckerSourceProgram "decl_val"=Some exactDeclValue.
Proof. rewrite <-checker_decl_value_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W word byte eqb.
Theorem checker_decl_tag_result fuel kind s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_code"[W(Z.of_nat(keyCode(ordinaryKey kind)))]s=Ok(values,final)->
 values=[ordinaryTag kind]/\final=s.
Proof.
 destruct fuel as[|fuel].
 - unfold invoke at 1;rewrite checker_decl_tag_lookup;cbn[exec bind];discriminate.
 - intro Run;destruct kind;cbn[ordinaryKey keyCode]in Run;
   unfold invoke at 1 in Run;rewrite checker_decl_tag_lookup in Run;
   cbn[exactDeclTag body exec declTagBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run;
   repeat progress(normalize_constants Run);
   destruct s;injection Run as Values Final;subst;split;reflexivity.
Qed.
Theorem checker_decl_value_source fuel kind s position index record ending tag n ps ty value hint height flags returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 ordinaryReader kind(frontInput(heap s))index=Success record ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_val"
 [position;W(Z.of_nat(keyCode(ordinaryKey kind)));W(Z.of_nat index);tag;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 final=s/\hd(W 0)returned=W(Z.of_nat ending)/\nth 1 returned(W 0)=ordinaryTag kind/\List.length returned=9%nat/\
 DeclarationPayload(heap final)(tl returned)record.
Proof.
 intros Size Source Run;destruct fuel as[|fuel].
 { unfold invoke at 1 in Run;rewrite checker_decl_value_lookup in Run;cbn[exec bind]in Run;discriminate. }
 destruct kind;cbn[ordinaryKey keyCode]in Run;
 unfold invoke at 1 in Run;rewrite checker_decl_value_lookup in Run;
 cbn[exactDeclValue body exec declValueBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run;
 repeat progress(normalize_constants Run).
 all:match type of Source with
 |ordinaryReader ?kind _ _=Success _ _=>
  match type of Run with
  |context[invoke ?program(exec ?program ?remaining)"rec_decl_obj" ?args ?ready]=>
   destruct(invoke program(exec program remaining)"rec_decl_obj"args ready)as[[object after]|error]eqn:Object;
   cbn[bind]in Run;[|discriminate];
   destruct(checker_rec_decl_obj_typed_full remaining kind ready index record ending object after
    ltac:(cbn[heap];exact Size)ltac:(cbn[heap];exact Source)Object)as[After[Header Payload]];subst after
  end
 end.
 all:repeat progress(normalize_constants Run).
 all:match type of Source with
 |ordinaryReader ?kind _ _=Success _ _=>
  match type of Run with
  |context[invoke ?program(exec ?program ?remaining)"decl_code" ?args ?ready]=>
   destruct(invoke program(exec program remaining)"decl_code"args ready)as[[codes after]|error]eqn:Codes;
   cbn[bind]in Run;[|discriminate];
   destruct(checker_decl_tag_result remaining kind ready codes after Codes)as[Values After];subst codes after
  end
 end.
 all:repeat progress(normalize_constants Run).
 all:destruct s;injection Run as Returned Final;subst returned final;
 split;[reflexivity|split;[exact Header|split;[reflexivity|split;[reflexivity|]]]].
 all:match type of Source with
 |ordinaryReader ?kind _ _=Success _ _=>
  match goal with|-DeclarationPayload ?m ?vs _=>
   assert(Reindex:vs=declarationRoutedPayload(ordinaryTag kind)object)by
    (destruct object as[|a[|b[|c[|d[|e[|f[|g[|h rest]]]]]]]];reflexivity);rewrite Reindex
  end;
  apply declaration_routed_payload;exact Payload
 end.
Qed.
Print Assumptions checker_decl_tag_result.
Print Assumptions checker_decl_value_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);indices={n:next(i for i,f in enumerate(functions)if f[0]==n)for n in ('decl_code','decl_val')}
 parts=' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({v//32 for v in indices.values()}))
 text=TEXT.replace('@PARTS@',parts).replace('@TAG@',f'{indices["decl_code"]:04d}').replace('@VALUE@',f'{indices["decl_val"]:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontDeclRouting.v').write_text(text)
 print('Generated original declaration tag/value routing into complete source payloads.')
if __name__=='__main__':main()
