#!/usr/bin/env python3
"""Link each actual level intern to the complete decoded frontend tables."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

HEADER = r'''(** All four actual level constructors preserve both source ID maps and
    expose exact finite physical level interpretations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaNameLevelState AguaLArenaLevelGraphExtension
  AguaLFrontNameMeaning AguaLFrontLevelMeaning AguaLFrontNameTable AguaLFrontLevelTable
  AguaLFrontParamTables AguaLFrontSuccTables AguaLFrontBinaryTables AguaLFrontLevelCode
  AguaCheckerSourceProgram AguaCheckerSourcePart001 AguaCheckerKeyedFind AguaCheckerWordPush AguaCheckerWordIntern
  AguaCheckerLevelColumnPush AguaCheckerLevelGraph AguaCheckerLevelIntern AguaCheckerPairColumnPush AguaCheckerPairLevelIntern.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLArenaLevelGraphExtension
  AguaLFrontNameMeaning AguaLFrontLevelMeaning AguaLFrontNameTable AguaLFrontLevelTable
  AguaLFrontParamTables AguaLFrontSuccTables AguaLFrontBinaryTables AguaLFrontLevelCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_apply_level_definition : AguaCheckerSourceFn0037=
  exactFrontLevel "level_fresh" "name_get" "level_get" "intern_succ" "intern_max" "intern_imax" "intern_param" "level_put".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_apply_level_lookup : lookup AguaCheckerSourceProgram "apply_level"=
  Some(exactFrontLevel "level_fresh" "name_get" "level_get" "intern_succ" "intern_max" "intern_imax" "intern_param" "level_put").
Proof. rewrite <-checker_apply_level_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    text=HEADER
    for stem,binary,base,scratch,result in [('succ',False,67108864,2214592512,'Syntax.LSucc left'),('param',False,268435456,2415919104,'Syntax.LParam left'),('max',True,134217728,2281701376,'Syntax.LMax left right'),('imax',True,201326592,2348810240,'Syntax.LIMax left right')]:
        inputs='a b left right' if binary else 'a left'
        meaning='FrontNameMeaning' if stem=='param' else 'FrontLevelMeaning levels'
        hypothesis=f'{meaning} (heap state) a left ->'+ (' FrontLevelMeaning levels (heap state) b right ->' if binary else '')
        actual='a;b' if binary else 'a'
        lemma='front_binary_tables' if binary else f'front_{stem}_tables'
        semantic=('true' if stem=='imax' else 'false')+' left right' if binary else 'left'
        callargs='a b' if binary else 'a'
        text+=fr'''Theorem checker_front_intern_{stem} names levels fuel state {inputs} returned final nameHandles nameValues levelHandles levelValues :
  NameLevelState names levels (heap state) -> {hypothesis}
  FrontNameTable (heap state) nameHandles nameValues -> FrontLevelTable levels (heap state) levelHandles levelValues ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_{stem}" [{actual}] state=Ok(returned,final) ->
  locals final=locals state /\ exists value levels',returned=[value] /\ LevelViewsExtend levels levels' /\
  NameLevelState names levels' (heap final) /\
  FrontNameTable (heap final) nameHandles nameValues /\ FrontLevelTable levels' (heap final) levelHandles levelValues /\
  FrontLevelMeaning levels' (heap final) value ({result}).
Proof.
  intros State Left {'Right ' if binary else ''}Names Levels Run.
'''
        if stem!='param':text+=f'  pose proof checker_{stem}_push_complete_lookup as Push;rewrite checker_arena_tag_table_exact in Push.\n'
        text+=fr'''  exact ({lemma} names levels {semantic} AguaCheckerSourceProgram fuel "intern_{stem}" "{stem}_find" "{stem}_push"
    (W {base}) (W {scratch}) state {callargs} returned final nameHandles nameValues levelHandles levelValues
    State Left {'Right ' if binary else ''}Names Levels ltac:(split;reflexivity) checker_{stem}_find_keyed_lookup
    {'checker_param_push_complete_lookup' if stem=='param' else 'Push'} checker_intern_{stem}_complete_lookup Run).
Qed.
Print Assumptions checker_front_intern_{stem}.
'''
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontLevelInterns.v').write_text(text)
    print('Generated actual level constructor frontend table contracts.')

if __name__=='__main__':main()
