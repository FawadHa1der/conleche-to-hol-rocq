#!/usr/bin/env python3
"""Check the complete actual name/level interner call closures against exact disjoint footprints."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
CONFIG=[('Succ','succ','CSucc',6,7,55,6),('Max','max','CMax',10,11,56,10),('IMax','imax','CIMax',12,13,57,12),('Param','param','CParam',14,15,55,14),('NNum','nnum','CNum',37,38,55,38),('NStr','nstr','CStr',35,36,55,36)]
def calls(node):
 if not isinstance(node,list):return set()
 found={node[2]}if node and node[0]=='call'else set()
 for child in node:found|=calls(child)
 return found
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);by={f[0]:(i,f)for i,f in enumerate(functions)}
 a.output.mkdir(parents=True,exist_ok=True)
 for cap,stem,ctor,ra,sa,col,ca in CONFIG:
  pending=['intern_'+stem];names=set()
  while pending:
   n=pending.pop()
   if n in names:continue
   names.add(n);pending+=sorted(calls(by[n][1][3])-names)
  names=sorted(names,key=lambda n:by[n][0]);parts=' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({by[n][0]//32 for n in names}))
  text=f'''(** Exact pinned {stem} callee closure preserves the complete expression
    arena footprint. The declared metadata column is disjoint from expressions. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLExtraProtectedWrites AguaLArenaExtraProtectedMemory AguaLArenaExtraConstructorFrame
 AguaLArenaSchemas AguaLFrontNonExprFrame AguaCheckerSourceProgram {parts}.
Import ListNotations X64Words AguaL AguaLExtraProtectedWrites AguaLArenaExtraProtectedMemory AguaLArenaExtraConstructorFrame
 AguaLArenaSchemas AguaLFrontNonExprFrame.
Open Scope string_scope.
Unset Implicit Arguments.
Definition {stem}ExpressionFrameCalls name:='''+'||'.join(f'String.eqb name "{n}"'for n in names)+'.\n'
  for n in names:
   text+=f'''Theorem checker_{stem}_closure_{n}:lookup AguaCheckerSourceProgram "{n}"=Some AguaCheckerSourceFn{by[n][0]:04d}.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{stem}_footprint_{n}:extraStoreWrites {ra} {sa} {col}(W {ca}){stem}ExpressionFrameCalls(body AguaCheckerSourceFn{by[n][0]:04d})=true.
Proof. vm_compute;reflexivity. Qed.
'''
  text+=f'''Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_{stem}_expression_store_program:ExtraStoreProgram {ra} {sa} {col}(W {ca}){stem}ExpressionFrameCalls AguaCheckerSourceProgram.
Proof.
 intros name fd Allowed Lookup;unfold {stem}ExpressionFrameCalls in Allowed;rewrite !orb_true_iff in Allowed.
'''
  pattern='Allowed'
  for _ in names[1:]:pattern='['+pattern+'|Allowed]'
  text+=' destruct Allowed as'+pattern+';apply String.eqb_eq in Allowed;subst name.\n'
  for n in names:text+=f' - rewrite checker_{stem}_closure_{n} in Lookup;injection Lookup as <-;exact checker_{stem}_footprint_{n}.\n'
  text+=f'''Qed.
Theorem checker_{stem}_nonexpr_frame fuel args s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_{stem}"args s=Ok(values,final)->NonExprFrame(heap s)(heap final).
Proof.
 intro Run;pose proof(@call_extra_store_frame {ra} {sa} {col}(W {ca}){stem}ExpressionFrameCalls AguaCheckerSourceProgram fuel "intern_{stem}"args s values final
 ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)checker_{stem}_expression_store_program eq_refl Run)as[Arrays Controls Bytes Globals Sizes].
 apply(nonexpr_extra_frame {ctor} {col});[unfold NameLevelConstructor;auto|unfold NameLevelColumn;auto|].
 constructor;[intros a E R S C;apply Arrays;assumption|exact Controls|apply Sizes].
Qed.
Print Assumptions checker_{stem}_nonexpr_frame.
'''
  (a.output/f'AguaCheckerFront{cap}NonExprFrame.v').write_text(text)
  print(stem,','.join(names))
if __name__=='__main__':main()
