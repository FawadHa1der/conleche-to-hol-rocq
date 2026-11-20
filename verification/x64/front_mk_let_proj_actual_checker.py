#!/usr/bin/env python3
"""Hash-bound source certificates for the actual mk_let/mk_proj prefixes and metadata."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from embed_checker import Encoder,read_program

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 data,functions=read_program(source);encoder=Encoder('AguaCheckerSource',data)
 ids={n:next(i for i,f in enumerate(functions)if f[0]==n)for n in ['der_b','mk_let','mk_proj']}
 parts=' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({i//32 for i in ids.values()}))
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLHeapReadOnly AguaLReadOnlyCallPrefix
 AguaLMetadataFrame AguaLMetadataEffects AguaLMkTripleAccepted AguaCheckerSourceProgram AguaCheckerSourceData {parts}.
Import ListNotations X64Words AguaL AguaLHeapReadOnly AguaLReadOnlyCallPrefix
 AguaLMetadataFrame AguaLMetadataEffects AguaLMkTripleAccepted.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_triple_der_b_lookup:lookup AguaCheckerSourceProgram "der_b"=Some AguaCheckerSourceFn{ids['der_b']:04d}.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_triple_der_b_read_only:heapReadOnlyb(body AguaCheckerSourceFn{ids['der_b']:04d})=true.
Proof. vm_compute;reflexivity. Qed.
'''
 for name,total,keep,column,intern,expected_prefix in [('let',16,7,45,'intern_letE',5),('proj',10,5,46,'intern_proj',3)]:
  idx=ids['mk_'+name];body=functions[idx][3];commands=[]
  while isinstance(body,list)and body[0]=='seq':commands.append(body[1]);body=body[2]
  if len(commands)!=expected_prefix+2 or commands[-2]!=['call',[str(keep)],intern,[['v','0'],['v','1'],['v','2']]] or body!=['ret',['v',str(keep)]]:raise ValueError('unexpected mk shape '+name)
  prefix='['+';'.join(encoder.stmt(c)for c in commands[:-2])+']'
  update=encoder.stmt(commands[-1])
  text+=f'''Definition checker_mk_{name}_actual_prefix:list stmt:={prefix}.
Definition checker_mk_{name}_actual_update:stmt:={update}.
Theorem checker_mk_{name}_actual_definition:AguaCheckerSourceFn{idx:04d}=exactMkTriple {total} checker_mk_{name}_actual_prefix "{intern}" {keep} checker_mk_{name}_actual_update.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_mk_{name}_actual_lookup:lookup AguaCheckerSourceProgram "mk_{name}"=Some(exactMkTriple {total} checker_mk_{name}_actual_prefix "{intern}" {keep} checker_mk_{name}_actual_update).
Proof. rewrite <-checker_mk_{name}_actual_definition;vm_compute;reflexivity. Qed.
Theorem checker_mk_{name}_actual_prefix_safe:forallb(readPrefixSafeb[0%nat;1%nat;2%nat]"der_b")checker_mk_{name}_actual_prefix=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_mk_{name}_actual_metadata_safe:metadataSafeb {column} {keep} "der_b" checker_mk_{name}_actual_update=true.
Proof. vm_compute;reflexivity. Qed.
'''
 text+='Local Opaque AguaCheckerSourceProgram exec invoke U W.\n'
 for name,total,keep,column,intern in [('let',16,7,45,'intern_letE'),('proj',10,5,46,'intern_proj')]:
  text+=fr'''Theorem checker_mk_{name}_actual_accepted fuel s a b c values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"mk_{name}"[a;b;c]s=Ok(values,final)->
 locals final=locals s /\exists childFuel prepared interned returned,
 heap prepared=heap s /\invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram childFuel)"{intern}"[a;b;c]prepared=Ok(returned,interned) /\
 values=[hd(W 0)returned] /\MetadataFrame {column}(heap interned)(heap final).
Proof.
 intro Run;exact(mk_triple_invoke_accepted {column} {total} {keep} "der_b" AguaCheckerSourceFn{ids['der_b']:04d} AguaCheckerSourceProgram fuel "mk_{name}" checker_mk_{name}_actual_prefix "{intern}" checker_mk_{name}_actual_update s a b c values final
 checker_triple_der_b_lookup checker_triple_der_b_read_only checker_mk_{name}_actual_prefix_safe checker_mk_{name}_actual_metadata_safe checker_mk_{name}_actual_lookup Run).
Qed.
Print Assumptions checker_mk_{name}_actual_accepted.
'''
 args.output.mkdir(parents=True,exist_ok=True);target=args.output/'AguaCheckerFrontMkLetProjActual.v'
 if target.exists():raise ValueError('refusing to overwrite '+str(target))
 target.write_text(text);print('Generated exact mk_let/mk_proj with real der_b and intern invocations.')
if __name__=='__main__':main()
