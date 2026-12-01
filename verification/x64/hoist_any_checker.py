#!/usr/bin/env python3
"""Bind exact original hoist_any to the complete nonzero-target decision."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);i=next(i for i,f in enumerate(functions)if f[0]=='hoist_any')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLHoistAny AguaLHoistAnyMeaning AguaLPrepareOutputJoin AguaLPrepareUsedMeaning
 AguaCheckerSourceProgram AguaCheckerSourcePart{i//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistAny AguaLHoistAnyMeaning AguaLPrepareOutputJoin AguaLPrepareUsedMeaning.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_hoist_any_definition:AguaCheckerSourceFn{i:04d}=exactHoistAny "hoist_any".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_any_lookup:lookup AguaCheckerSourceProgram "hoist_any"=Some(exactHoistAny "hoist_any").
Proof. rewrite <-checker_hoist_any_definition;vm_compute;reflexivity. Qed.
'''+r'''Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_any fuel base count s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_any"[base;count;W 0]s=Ok(values,final)->
 exists flag,values=[anyWord flag]/\heap final=heap s/\locals final=locals s/\
 (flag=false<->forall query,U query<U count->readWord(heap s)(tier0 200)(add base query)=W 0).
Proof.
 intro Run;destruct(execution AguaCheckerSourceProgram fuel "hoist_any" base count(W 0)s values final checker_hoist_any_lookup Run)as[Values Final].
 assert(Zero:U(W 0)=0)by(rewrite U_W;reflexivity).
 rewrite Zero,Z.sub_0_r in Values.
 exists(hoistAny(Z.to_nat(U count))(heap s)base(W 0));split;[exact Values|rewrite Final;cbn[heap locals];split;[reflexivity|split;[reflexivity|]]].
 rewrite all_zero;split.
 - intros Clear query Inside;pose proof(Clear(Z.to_nat(U query))ltac:(apply Z2Nat.inj_lt;pose proof(U_range query);pose proof(U_range count);lia))as Read.
   rewrite(advance_zero(Z.to_nat(U query))query ltac:(rewrite Z2Nat.id;pose proof(U_range query);lia))in Read;exact Read.
 - intros Clear offset Inside.
   assert(Index:U(W(Z.of_nat offset))=Z.of_nat offset).
   { apply(preparation_index_unsigned count offset);apply Nat2Z.inj_lt in Inside;rewrite Z2Nat.id in Inside by(pose proof(U_range count);lia);exact Inside. }
   rewrite(advance_zero offset(W(Z.of_nat offset))Index);apply Clear;rewrite Index.
   apply Nat2Z.inj_lt in Inside;rewrite Z2Nat.id in Inside by(pose proof(U_range count);lia);exact Inside.
Qed.
Print Assumptions checker_hoist_any.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistAny.v').write_text(text)
 print('Generated original complete target-emptiness decision and unchanged heap.')
if __name__=='__main__':main()
