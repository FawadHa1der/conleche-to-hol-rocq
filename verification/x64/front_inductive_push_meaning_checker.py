#!/usr/bin/env python3
"""Connect actual declaration publication to full tag-six inductive row meaning."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontParamPutRoom AguaLFrontDeclPushExecution AguaLFrontDeclPushFrame AguaLFrontDeclPushGeometry AguaLFrontDeclRowMeaning
 AguaLFrontInductiveInstallMap AguaLFrontInductiveInstallInfoArray AguaLFrontInductiveRowMeaning
 AguaCheckerSourceProgram AguaCheckerFrontDeclPush.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontParamPutRoom AguaLFrontDeclPushExecution AguaLFrontDeclPushFrame AguaLFrontDeclPushGeometry AguaLFrontDeclRowMeaning
 AguaLFrontInductiveInstallMap AguaLFrontInductiveInstallInfoArray AguaLFrontInductiveRowMeaning.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_push_meaning names levels lists graph persistent scratch fuel s base count parameterWord lower infos params returned final handles nameHandles levelHandles raw:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 U count=Z.of_nat(List.length infos)->U parameterWord=Z.of_nat params->PermanentInfoVector levels(heap s)lower base infos->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_push"[W 6;W 0;base;count;parameterWord;W 0;W 0;W 0]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 words(heap final)(tier0 68)=words(heap s)(tier0 68)/\
 exists row,ld64(heap s)(tier0 67)(W 0)=Ok row/\U row<1152921504606846976/\
 readWord(heap final)(tier0 67)(W 0)=add row(W 1)/\PermanentIndRow levels(heap final)row lower infos params/\
 (forall old field,U old<U row->0<=field<8->readWord(heap final)(tier0 67)(declField old field)=readWord(heap s)(tier0 67)(declField old field)).
Proof.
 intros Before Count Params Vector Run.
 destruct(checker_decl_push_storage fuel s(W 6)(W 0)base count parameterWord(W 0)(W 0)(W 0)returned final Run)
 as[Returned[Locals[row[Row[Small[Header[Fields[Old Frame]]]]]]]].
 pose proof(checker_decl_push_source_state fuel s(W 6)(W 0)base count parameterWord(W 0)(W 0)(W 0)returned final names levels lists graph persistent scratch handles nameHandles levelHandles raw Before Run)as After.
 destruct(decl_push_success AguaCheckerSourceProgram fuel "decl_push" s(W 6)(W 0)base count parameterWord(W 0)(W 0)(W 0)returned final checker_decl_push_lookup Run)
 as[_[_[actual[_[_[_[_ Memory]]]]]]].
 assert(Array:words(heap final)(tier0 68)=words(heap s)(tier0 68)).
 { rewrite Memory;apply decl_push_other;discriminate. }
 split;[exact Returned|split;[exact Locals|split;[exact After|split;[exact Array|]]]].
 exists row;split;[exact Row|split;[exact Small|split;[exact Header|split;[|exact Old]]]].
 exists base,count,parameterWord;split.
 - apply declaration_row_readback;[reflexivity|intros field Bound;rewrite(Fields(Z.of_nat field))by lia;rewrite Nat2Z.id;reflexivity].
 - split;[exact Count|split;[exact Params|]].
   exact(permanent_info_vector_array names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw lower base infos Before After Array Vector).
Qed.
Print Assumptions checker_inductive_push_meaning.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductivePushMeaning.v').write_text(TEXT)
 print('Generated actual tag-six inductive declaration publication and full physical readback.')
if __name__=='__main__':main()
