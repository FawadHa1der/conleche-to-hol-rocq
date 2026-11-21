#!/usr/bin/env python3
"""Connect actual literal writers and interners to maintained live allocation bounds."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaLiteralPoolBounded AguaLArenaLiteralRawRelation AguaLArenaLiteralInternBounded
 AguaLFrontStringWriteFrame AguaLFrontNatDecFrame AguaLFrontNatDecSlice AguaLFrontEscapeLoopCode AguaLFrontStrPutAllocation
 AguaCheckerSourceProgram AguaCheckerStringRead AguaCheckerFrontNatLiteralRead AguaCheckerFrontLiteralPush AguaCheckerFrontLiteralIntern
 AguaCheckerFrontNatDec AguaCheckerFrontLiteralPool AguaCheckerFrontEscapeLoop AguaCheckerFrontStrPut AguaCheckerFrontStringSource AguaCheckerFrontStringFrame.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaLiteralPoolBounded AguaLArenaLiteralRawRelation AguaLArenaLiteralInternBounded
 AguaLFrontStringWriteFrame AguaLFrontNatDecFrame AguaLFrontNatDecSlice AguaLFrontEscapeLoopCode AguaLFrontStrPutAllocation.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition literalSourcePut(stringKind:bool):=if stringKind then "str_put_esc" else "nat_dec".
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_literal_put_allocation stringKind fuel s start ending values final:
 PoolOK(heap s)->invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(literalSourcePut stringKind)[start;ending]s=Ok(values,final)->
 locals final=locals s /\StringWriteFrame(heap s)(heap final) /\PoolOK(heap final) /\PoolPrefixAgree(heap s)(heap final)(poolTop(heap s)) /\
 exists count,values=[poolTop(heap s);count] /\U(poolTop(heap final))=U(poolTop(heap s))+U count.
Proof.
 intros OK Run;destruct stringKind.
 - destruct(checker_str_put_escape_frame fuel s start ending values final Run)as[Locals Frame].
   destruct(checker_str_put_source_output fuel s start ending values final OK Run)as[count[output[Values[Decoded[Count[Bytes[After Prefix]]]]]]].
   destruct(str_put_allocation AguaCheckerSourceProgram fuel escapeClasses "str_put_esc" "esc_one" "utf8_put"s start ending values final
    checker_str_put_esc_lookup checker_escape_read_contract checker_escape_write_contract OK Run)as[other[Other[Write[Top[Unsigned Room]]]]].
   rewrite Values in Other;injection Other as Same;subst other;repeat first[assumption|split];exists count;auto.
 - destruct(checker_nat_dec_execution fuel s start ending values final Run)as[Locals Model].
   pose proof(nat_dec_model_frame fuel(heap s)start ending values(heap final)Model)as Frame.
   destruct(checker_nat_dec_pool fuel s start ending values final OK Run)as[After[Prefix[count[Values Top]]]].
   assert(Slice:U(poolTop(heap s))+U count=U(poolTop(heap final))).
   { apply(nat_dec_slice_bounded fuel(heap s)start ending(poolTop(heap s))count(heap final)OK);now rewrite <-Values. }
   repeat first[assumption|split];exists count;split;[exact Values|symmetry;exact Slice].
Qed.
Theorem checker_literal_intern_bounded stringKind fuel s o l on persistent scratch values final:
 LiteralRawStore(heap s)on persistent scratch->LiteralPoolBounded(heap s)->U o+U l<=U(poolTop(heap s))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(literalSourceIntern stringKind)[o;l]s=Ok(values,final)->LiteralPoolBounded(heap final).
Proof.
 intros Store Bounds Slice;apply literal_intern_bounded with(kind:=literalSourceKind stringKind)(on:=on)(persistent:=persistent)(scratch:=scratch)
 (hashName:="lit_hash")(findName:=literalSourceFind stringKind)(matchName:=literalSourceMatch stringKind)(eqName:="limbs_eq")
 (pushName:=literalSourcePush stringKind)(pb:=W 536870912)(sb:=W 2684354560);
 [exact Store|exact Bounds|exact Slice|exact checker_lit_hash_lookup|exact checker_limbs_eq_lookup|
 destruct stringKind;[exact checker_lit_match_str_lookup|exact checker_lit_match_lookup]|
 destruct stringKind;[exact checker_lit_find_str_lookup|exact checker_lit_find_lookup]|
 destruct stringKind;[exact checker_lit_push_str_lookup|exact checker_lit_push_lookup]|
 destruct stringKind;[exact checker_intern_lit_str_lookup|exact checker_intern_lit_lookup]].
Qed.
Print Assumptions checker_literal_put_allocation.
Print Assumptions checker_literal_intern_bounded.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLiteralBounds.v').write_text(TEXT)
 print('Generated original literal allocation/frontier and complete live-slice preservation endpoints.')
if __name__=='__main__':main()
