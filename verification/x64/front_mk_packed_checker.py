#!/usr/bin/env python3
"""Prove exact actual mk_app/mk_lam/mk_forall metadata wrapper executions."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from embed_checker import Encoder,read_program

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 data,functions=read_program(source);encoder=Encoder('AguaCheckerSource',data)
 instances=[('app',4,5,42),('lam',28,29,43),('forall',30,31,44)]
 ids={n:next(i for i,f in enumerate(functions)if f[0]==n)for n in ['der_b','expr_get',*[f'mk_{x[0]}'for x in instances]]}
 parts=' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({i//32 for i in ids.values()}))
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLHeapReadOnly AguaLMetadataFrame AguaLMetadataEffects
 AguaLMkPackedCode AguaLMkPackedAccepted AguaLFrontIdGet AguaCheckerSourceProgram AguaCheckerSourceData {parts}.
Import ListNotations X64Words AguaL AguaLHeapReadOnly AguaLMetadataFrame AguaLMetadataEffects AguaLMkPackedCode AguaLMkPackedAccepted AguaLFrontIdGet.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_der_b_lookup:lookup AguaCheckerSourceProgram "der_b"=Some AguaCheckerSourceFn{ids['der_b']:04d}.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_der_b_read_only:heapReadOnlyb(body AguaCheckerSourceFn{ids['der_b']:04d})=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_expr_get_lookup:lookup AguaCheckerSourceProgram "expr_get"=Some(exactFrontIdGet 66(W 72)74"esp_find").
Proof. vm_compute;reflexivity. Qed.
'''
 for name,first,second,column in instances:
  idx=ids['mk_'+name];body=functions[idx][3];commands=[]
  while isinstance(body,list)and body[0]=='seq':commands.append(body[1]);body=body[2]
  if len(commands)!=4 or commands[3][0]!='if'or body!=['ret',['v','5']]:raise ValueError('unexpected mk wrapper shape '+name)
  update=encoder.stmt(commands[3][2])
  text+=f'''Definition checker_mk_{name}_update:stmt:={update}.
Theorem checker_mk_{name}_definition:AguaCheckerSourceFn{idx:04d}=exactMkPacked "intern_{name}"(W {first})(W {second})checker_mk_{name}_update.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_mk_{name}_lookup:lookup AguaCheckerSourceProgram "mk_{name}"=Some(exactMkPacked "intern_{name}"(W {first})(W {second})checker_mk_{name}_update).
Proof. rewrite <-checker_mk_{name}_definition;vm_compute;reflexivity. Qed.
Theorem checker_mk_{name}_metadata:metadataSafeb {column} 5 "der_b" checker_mk_{name}_update=true.
Proof. vm_compute;reflexivity. Qed.
'''
 text+='Local Opaque AguaCheckerSourceProgram exec invoke U W.\n'
 for name,first,second,column in instances:
  text+=f'''Theorem checker_mk_{name}_accepted fuel s a b values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"mk_{name}"[a;b]s=Ok(values,final)->
 locals final=locals s /\\exists childFuel prepared interned returned,
 heap prepared=heap s /\\invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram childFuel)"intern_{name}"[a;b]prepared=Ok(returned,interned) /\\
 values=[hd(W 0)returned] /\\MetadataFrame {column}(heap interned)(heap final).
Proof.
 intro Run;exact(mk_packed_invoke_accepted {column} "der_b" AguaCheckerSourceFn{ids['der_b']:04d} AguaCheckerSourceProgram fuel "mk_{name}" "intern_{name}"(W {first})(W {second})checker_mk_{name}_update s a b values final
 checker_der_b_lookup checker_der_b_read_only checker_mk_{name}_metadata checker_mk_{name}_lookup Run).
Qed.
Print Assumptions checker_mk_{name}_accepted.
'''
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontMkPacked.v').write_text(text)
 print('Generated exact three metadata wrappers, actual der_b read-only proof, and actual expr_get binding.')
if __name__=='__main__':main()
