#!/usr/bin/env python3
"""Connect original natural allocation and lookup to live pool and shared literal stores."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaSchemas AguaLArenaRelation
 AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralRawFindLogical
 AguaLFrontNatDecModel AguaLFrontNatDecPool AguaCheckerSourceProgram AguaCheckerFrontNatDec AguaCheckerFrontNatLiteralRead AguaCheckerStringRead.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaSchemas AguaLArenaRelation
 AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralRawFindLogical
 AguaLFrontNatDecModel AguaLFrontNatDecPool.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_nat_dec_pool fuel s start ending values final:
 PoolOK(heap s)->invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_dec"[start;ending]s=Ok(values,final)->
 PoolOK(heap final) /\PoolPrefixAgree(heap s)(heap final)(poolTop(heap s)) /\
 exists count,values=[poolTop(heap s);count] /\poolTop(heap final)=add(poolTop(heap s))count.
Proof. intros OK Run;apply nat_dec_model_pool with(fuel:=fuel)(start:=start)(ending:=ending);[exact OK|exact(proj2(checker_nat_dec_execution _ _ _ _ _ _ Run))]. Qed.
Theorem checker_lit_find_shared_store fuel s tier rows offset count values final:
 LiteralRawTier(heap s)tier rows->TierLayout(constructorSchema CLit)(heap s)tier->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lit_find"[tier;offset;count;literalRawHash(W 0,poolWords(heap s)offset count)]s=Ok(values,final)->
 final=s /\LiteralRawFindResult tier rows(W 0,poolWords(heap s)offset count)values.
Proof. apply literal_raw_find_nat_correct with(matchName:="lit_match")(eqName:="limbs_eq");[exact checker_limbs_eq_lookup|exact checker_lit_match_lookup|exact checker_lit_find_lookup]. Qed.
Print Assumptions checker_nat_dec_pool.
Print Assumptions checker_lit_find_shared_store.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLiteralPool.v').write_text(TEXT)
 print('Generated exact original nat_dec live-pool preservation and shared literal lookup endpoints.')
if __name__=='__main__':main()
