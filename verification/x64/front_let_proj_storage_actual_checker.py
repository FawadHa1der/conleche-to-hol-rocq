#!/usr/bin/env python3
"""Hash-bound exact source certificates for collision-aware let/projection storage."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from embed_checker import read_program

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source)
 names=['letE_find','proj_find','letE_push','proj_push']
 ids={n:next(i for i,f in enumerate(functions)if f[0]==n)for n in names}
 parts=' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({i//32 for i in ids.values()}))
 text=f'''From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Words AguaL AguaLArenaTripleExprLayout AguaLArenaTripleFindCode
 AguaLArenaTripleFindReady AguaLArenaTripleFindInvoke AguaLArenaTriplePushCode
 AguaCheckerSourceProgram AguaCheckerSourceData {parts}.
Import ListNotations X64Words AguaL AguaLArenaTripleExprLayout AguaLArenaTripleFindCode
 AguaLArenaTripleFindReady AguaLArenaTripleFindInvoke AguaLArenaTriplePushCode.
Open Scope string_scope.
Unset Implicit Arguments.
'''
 for stem,kind in [('letE','TLet'),('proj','TProj')]:
  for action,template in [('find','exactTripleFind'),('push','completeTriplePush')]:
   name=stem+'_'+action;idx=ids[name]
   text+=f'''Theorem checker_{name}_triple_definition:AguaCheckerSourceFn{idx:04d}={template} {kind}.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{name}_triple_lookup:lookup AguaCheckerSourceProgram "{name}"=Some({template} {kind}).
Proof. rewrite <-checker_{name}_triple_definition;vm_compute;reflexivity. Qed.
'''
 text+='Local Opaque AguaCheckerSourceProgram exec invoke U W.\n'
 for stem,kind in [('letE','TLet'),('proj','TProj')]:
  text+=fr'''Theorem checker_{stem}_find_triple_actual fuel s tier a b c hash values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"{stem}_find"[tier;a;b;c;hash]s=Ok(values,final)->
 values=tripleFindProbe {kind}(heap s)tier a b c hash /\final=s /\values<>[].
Proof.
 intro Run;exact(triple_find_invoke {kind} AguaCheckerSourceProgram "{stem}_find" fuel s tier a b c hash values final checker_{stem}_find_triple_lookup Run).
Qed.
Print Assumptions checker_{stem}_find_triple_actual.
'''
 args.output.mkdir(parents=True,exist_ok=True);target=args.output/'AguaCheckerLetProjStorageActual.v'
 if target.exists():raise ValueError('refusing to overwrite '+str(target))
 target.write_text(text);print('Generated exact let/projection source storage certificates.')
if __name__=='__main__':main()
