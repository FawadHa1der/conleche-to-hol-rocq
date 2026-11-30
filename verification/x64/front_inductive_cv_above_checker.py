#!/usr/bin/env python3
"""Derive parameter-slice separation from the original constant-value allocator."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentExtension
 AguaLFrontInductiveInstallAbove AguaCheckerSourceProgram AguaCheckerFrontInductiveCvStorage.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentExtension AguaLFrontInductiveInstallAbove.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_cv_allocated_above fuel s q n ps ty lower returned final:
 PermanentOwned(heap s)q(W 4)->lower<=U(readWord(heap s)(tier0 68)(W 0))+1->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"ind_cv"[q;n;ps;ty]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\PermanentExtension(heap s)(heap final)q(W 4)/\PermanentCvAbove(heap final)q lower.
Proof.
 intros Owned Lower Run.
 destruct(checker_inductive_cv_storage fuel s q n ps ty returned final Owned Run)
 as(Returned&Locals&Extension&nh&th&pool&count&loaded&Base&Header&Memory&Slice&Ready&Preserved).
 assert(LoadedOwned:PermanentOwned(heap loaded)q(W 4)).
 { split;[exact Ready|].
   pose proof(proj2(permanent_extended_owned _ _ _ _ Extension))as Block.
   unfold WorkBlock in Block|-*;rewrite(permanent_preserved_header _ _ _ _ Preserved)in Block;exact Block. }
 assert(Pointer:readWord(heap final)(tier0 68)(add q(W 1))=add pool(W 1)).
 { rewrite Memory;cbn[heap].
   exact(permanent_words_value[nh;add pool(W 1);count;th](heap loaded)q(W 4)0 1(add pool(W 1))LoadedOwned ltac:(change(0+4<=4);lia)eq_refl). }
 split;[exact Returned|split;[exact Locals|split;[exact Extension|]]].
 apply(permanent_cv_above_pointer(heap final)q lower pool Pointer);rewrite Base;exact Lower.
Qed.
Print Assumptions checker_inductive_cv_allocated_above.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveCvAbove.v').write_text(TEXT)
 print('Generated original CV allocation parameter separation proof.')
if __name__=='__main__':main()
