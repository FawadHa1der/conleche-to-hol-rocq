#!/usr/bin/env python3
"""Bind the complete declaration parameter writer to original lp_put source."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontParamPutCode AguaLFrontParamPutModel
 AguaLFrontParamPutNumber AguaLFrontParamPutExecution
 AguaLFrontParamPutFrame AguaLFrontDeclSourceState AguaLFrontTenSourceState
 AguaCheckerSourceProgram AguaCheckerFrontDecimalLeaves AguaCheckerFrontReadNatCode
 AguaCheckerFrontIdDecoding AguaCheckerFrontSparseRead AguaCheckerSourcePart@PART@.
Import ListNotations X64Words AguaL AguaLFrontParamPutCode AguaLFrontParamPutModel
 AguaLFrontParamPutNumber AguaLFrontParamPutExecution
 AguaLFrontParamPutFrame AguaLFrontDeclSourceState AguaLFrontTenSourceState.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_lp_put_definition:AguaCheckerSourceFn@INDEX@=exactParamPut "num_end" "read_nat" "name_get".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_lp_put_lookup:lookup AguaCheckerSourceProgram "lp_put"=Some(exactParamPut "num_end" "read_nat" "name_get").
Proof. rewrite <-checker_lp_put_definition;vm_compute;reflexivity. Qed.
Theorem checker_lp_put_children:ParamPutLookups AguaCheckerSourceProgram "num_end" "skip_digits" "read_nat" "name_get" "nsp_find".
Proof. constructor;[exact checker_num_end_lookup|exact checker_skip_digits_lookup|exact checker_read_nat_lookup|
 exact checker_name_get_lookup|exact checker_nsp_find_lookup]. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W paramPutModel.
Theorem checker_lp_put_execution fuel s start values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lp_put"[start]s=Ok(values,final)->
 locals final=locals s /\paramPutModel fuel(heap s)start=Some(values,heap final).
Proof. apply param_put_invoke with(numName:="num_end")(readName:="read_nat")(getName:="name_get")(digitsName:="skip_digits")(findName:="nsp_find");
 [exact checker_lp_put_lookup|exact checker_lp_put_children]. Qed.
Theorem checker_lp_put_storage fuel s start values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lp_put"[start]s=Ok(values,final)->
 locals final=locals s /\ParamWriteFrame(heap s)(heap final).
Proof.
 intro Run;destruct(checker_lp_put_execution fuel s start values final Run)as[Locals Model].
 split;[exact Locals|eapply param_put_model_frame;exact Model].
Qed.
Theorem checker_lp_put_source_state fuel s start values final names levels lists graph persistent scratch handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lp_put"[start]s=Ok(values,final)->
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles st.
Proof.
 intros State Run;destruct(checker_lp_put_storage fuel s start values final Run)as[Locals Frame].
 eapply decl_source_state;try exact State;try reflexivity;exact(param_decl_frame _ _ Frame).
Qed.
Print Assumptions checker_lp_put_definition.
Print Assumptions checker_lp_put_children.
Print Assumptions checker_lp_put_execution.
Print Assumptions checker_lp_put_source_state.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args();source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);i=next(i for i,f in enumerate(functions)if f[0]=='lp_put')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontParamPut.v').write_text(TEXT.replace('@PART@',f'{i//32:03d}').replace('@INDEX@',f'{i:04d}'))
 print('Generated exact original lp_put and computed source-ID/name append and full arena preservation.')
if __name__=='__main__':main()
