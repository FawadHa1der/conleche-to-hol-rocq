#!/usr/bin/env python3
"""Bind actual HN/HS clear, find and full-width fresh put to their source bodies."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source)
 specs=[('hn',76,75),('hs',75,73)]
 imports='''X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoClearCode AguaLArenaMemoClearInvoke
 AguaLArenaMemoFindCode AguaLArenaMemoFindFunction AguaLArenaMemoPutCode AguaLArenaMemoGrowCode
 AguaLArenaMemoFreshMemory AguaLArenaMemoGrowModel AguaLFrontTableOverwrite
 AguaLHoistMemoRelation AguaLHoistMemoPutInvoke AguaLHoistFrame AguaLHoistMemoFrame'''
 for kind in ['Clear','Find','Put']:
  ids={prefix:next(i for i,f in enumerate(functions)if f[0]==prefix+'_'+kind.lower())for prefix,_,_ in specs}
  parts=' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({i//32 for i in ids.values()}))
  text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import {imports} AguaCheckerSourceProgram {parts}.
Import ListNotations {imports}.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
'''
  for prefix,array,control in specs:
   name=prefix+'_'+kind.lower();schema=f'(MemoSchema {array}(W {control}))'
   exact={'Clear':f'exactMemoClear {schema}','Find':f'exactMemoFind {schema}','Put':f'exactMemoPut {schema}(memoGrowBlock {schema})'}[kind]
   text+=f'''Theorem checker_{name}_definition:AguaCheckerSourceFn{ids[prefix]:04d}={exact}.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{name}_lookup:lookup AguaCheckerSourceProgram "{name}"=Some({exact}).
Proof. rewrite <-checker_{name}_definition;vm_compute;reflexivity. Qed.
'''
  text+='Local Opaque AguaCheckerSourceProgram exec invoke U W.\n'
  for prefix,array,control in specs:
   name=prefix+'_'+kind.lower();schema=f'(MemoSchema {array}(W {control}))'
   if kind=='Clear':text+=fr'''Theorem checker_{name}_source fuel s values final table:
 HoistSparseRelation {schema}(heap s)table->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"{name}"[]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\HoistSparseRelation {schema}(heap final)(fun _=>None)/\HoistFrame(heap s)(heap final).
Proof.
 intros Relation Run.
 destruct(memo_clear_invoke_empty word word {schema} hoistWordCodec HoistWordValue AguaCheckerSourceProgram "{name}" fuel s values final table
 ltac:(discriminate)checker_{name}_lookup Relation Run)as[Values[Locals[Memory Result]]].
 split;[exact Values|split;[exact Locals|split;[exact Result|]]].
 rewrite Memory;apply AguaLHoistMemoFrame.clear;vm_compute;intuition discriminate.
Qed.
Print Assumptions checker_{name}_source.
'''
   elif kind=='Find':text+=fr'''Theorem checker_{name}_source fuel s key values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"{name}"[key;W 0]s=Ok(values,final)->
 values=memoFindModel {schema}(heap s)key(W 0)/\final=s/\values<>[].
Proof. intro Run;exact(memo_find_invoke AguaCheckerSourceProgram "{name}" {schema} fuel s key(W 0)values final checker_{name}_lookup Run). Qed.
Print Assumptions checker_{name}_source.
'''
   else:text+=fr'''Theorem checker_{name}_source fuel s key value slot steps values final table:
 HoistSparseRelation {schema}(heap s)table->key<>tombstone->
 memoFindModel {schema}(heap s)key(W 0)=[W 0;slot;steps]->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"{name}"[key;W 0;value;W 0;slot]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\HoistSparseRelation {schema}(heap final)(bindFront table key value)/\HoistFrame(heap s)(heap final).
Proof.
 intros Relation Allowed Miss Run.
 destruct(hoist_memo_put_fresh_invoke AguaCheckerSourceProgram fuel "{name}" {schema} s key value slot steps values final table
 checker_{name}_lookup ltac:(discriminate)Relation Allowed(proj2(U_range value))Miss Run)
 as[Values[Locals[Result[before[newslot[count[Memory Transition]]]]]]].
 split;[exact Values|split;[exact Locals|split;[exact Result|]]].
 rewrite Memory;eapply(AguaLHoistFrame.trans(heap s)before).
 - destruct Transition as[Same|[moved Growth]].
   + subst before;apply AguaLHoistFrame.refl.
   + eapply(AguaLHoistMemoFrame.grow {schema});[cbn[memoArray];lia|vm_compute;intuition discriminate|exact Growth].
 - apply AguaLHoistMemoFrame.fresh;[cbn[memoArray];lia|vm_compute;intuition discriminate].
Qed.
Print Assumptions checker_{name}_source.
'''
  a.output.mkdir(parents=True,exist_ok=True);(a.output/f'AguaCheckerHoistMemo{kind}.v').write_text(text)
 print('Generated original HN/HS clear/find/full-width fresh-put functions and source-state frames.')
if __name__=='__main__':main()
