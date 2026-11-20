#!/usr/bin/env python3
"""Bind the complete physical universe-list writer to original ls_put source."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontUniversePutCode AguaLFrontUniversePutModel
 AguaLFrontUniversePutNumber AguaLFrontUniversePutExecution
 AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaPoolReadback AguaLFrontStringWriteFrame
 AguaLFrontUniversePutFrame AguaLFrontUniversePutPool AguaLFrontUniversePutReadback AguaLFrontUniverseReadModel
 AguaCheckerSourceProgram AguaCheckerFrontDecimalLeaves AguaCheckerFrontReadNatCode
 AguaCheckerFrontIdDecoding AguaCheckerFrontSparseRead AguaCheckerSourcePart@PART@.
Import ListNotations X64Words AguaL AguaLFrontUniversePutCode AguaLFrontUniversePutModel
 AguaLFrontUniversePutNumber AguaLFrontUniversePutExecution
 AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaPoolReadback AguaLFrontStringWriteFrame
 AguaLFrontUniversePutFrame AguaLFrontUniversePutPool AguaLFrontUniversePutReadback AguaLFrontUniverseReadModel.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_ls_put_definition:AguaCheckerSourceFn@INDEX@=exactUniversePut "num_end" "read_nat" "level_get".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_ls_put_lookup:lookup AguaCheckerSourceProgram "ls_put"=Some(exactUniversePut "num_end" "read_nat" "level_get").
Proof. rewrite <-checker_ls_put_definition;vm_compute;reflexivity. Qed.
Theorem checker_ls_put_children:UniversePutLookups AguaCheckerSourceProgram "num_end" "skip_digits" "read_nat" "level_get" "lsp_find".
Proof. constructor;[exact checker_num_end_lookup|exact checker_skip_digits_lookup|exact checker_read_nat_lookup|
 exact checker_level_get_lookup|exact checker_lsp_find_lookup]. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W universePutModel.
Theorem checker_ls_put_execution fuel s start values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ls_put"[start]s=Ok(values,final)->
 locals final=locals s /\universePutModel fuel(heap s)start=Some(values,heap final).
Proof. apply universe_put_invoke with(numName:="num_end")(readName:="read_nat")(getName:="level_get")(digitsName:="skip_digits")(findName:="lsp_find");
 [exact checker_ls_put_lookup|exact checker_ls_put_children]. Qed.
Theorem checker_ls_put_storage fuel s start values final:
 PoolOK(heap s)->invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ls_put"[start]s=Ok(values,final)->
 locals final=locals s /\StringWriteFrame(heap s)(heap final) /\PoolOK(heap final) /\
 PoolPrefixAgree(heap s)(heap final)(poolTop(heap s)) /\exists entries count,
 values=[poolTop(heap s);count] /\universeReadFuel fuel(heap s)(add start(W 1))=Some entries /\
 U count=Z.of_nat(List.length entries) /\poolWords(heap final)(poolTop(heap s))count=map snd entries /\
 poolTop(heap final)=add(poolTop(heap s))count.
Proof.
 intros Pool Run;destruct(checker_ls_put_execution fuel s start values final Run)as[Locals Model].
 pose proof(universe_put_model_frame fuel(heap s)start values(heap final)Model)as Frame.
 destruct(universe_put_model_pool fuel(heap s)start values(heap final)Pool Model)as[Pool'[Prefix[count[Values Top]]]].
 destruct(universe_put_model_readback fuel(heap s)start values(heap final)Pool Model)as[entries[count'[Values'[Read[Length Contents]]]]].
 rewrite Values in Values';injection Values' as Same;subst count'.
 split;[exact Locals|split;[exact Frame|split;[exact Pool'|split;[exact Prefix|]]]].
 exists entries,count;auto.
Qed.
Print Assumptions checker_ls_put_storage.
Print Assumptions checker_ls_put_definition.
Print Assumptions checker_ls_put_children.
Print Assumptions checker_ls_put_execution.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args();source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);i=next(i for i,f in enumerate(functions)if f[0]=='ls_put')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontUniversePut.v').write_text(TEXT.replace('@PART@',f'{i//32:03d}').replace('@INDEX@',f'{i:04d}'))
 print('Generated exact original ls_put and complete physical source-ID hydration.')
if __name__=='__main__':main()
