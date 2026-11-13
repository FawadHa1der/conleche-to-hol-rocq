#!/usr/bin/env python3
"""Specialize exact front_init execution to the shared arena invariant."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
    _,functions=read_program(source);index=next(i for i,f in enumerate(functions) if f[0]=='front_init')
    text=f'''(** Exact front_init extends initialized constructor graphs through real ID calls.
    This theorem establishes shared arena preservation; full ID map decoding is separate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameGraphExtension
  AguaLArenaLevelGraphExtension AguaLFrontInitCode AguaLFrontInitState AguaCheckerFrontIdEffects
  AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d} AguaCheckerNullaryFind AguaCheckerNullaryPush AguaCheckerNullaryIntern.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameGraphExtension
  AguaLArenaLevelGraphExtension AguaLFrontInitCode AguaLFrontInitState.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_front_init_definition : AguaCheckerSourceFn{index:04d}=
  exactFrontInit "intern_nanon" "intern_zero" "name_put" "level_put".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_front_init_lookup : lookup AguaCheckerSourceProgram "front_init"=
  Some (exactFrontInit "intern_nanon" "intern_zero" "name_put" "level_put").
Proof. rewrite <-checker_front_init_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_front_init_state names levels fuel state values final :
  NameLevelState names levels (heap state) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "front_init" [] state=Ok(values,final) ->
  values=[W 0] /\\ locals final=locals state /\\
    exists names' levels',NameViewsExtend names names' /\\ LevelViewsExtend levels levels' /\\
      NameLevelState names' levels' (heap final).
Proof.
  intros Initial Run;eapply (front_init_invoke_state names levels checkerFrontIdCalls AguaCheckerSourceProgram fuel
    "front_init" "intern_nanon" "nanon_find" "nanon_push" checker_nanon_push_growth
    "intern_zero" "zero_find" "zero_push" checker_zero_push_growth "name_put" "level_put" state values final);
    [exact Initial|exact checker_front_id_closed|reflexivity|reflexivity|
      exact checker_nanon_find_lookup|exact checker_nanon_push_lookup|exact checker_intern_nanon_lookup|
      exact checker_zero_find_lookup|exact checker_zero_push_lookup|exact checker_intern_zero_lookup|
      exact checker_front_init_lookup|exact Run].
Qed.
Print Assumptions checker_front_init_state.
'''
    args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInitState.v').write_text(text)
    print('Generated exact front_init shared-state theorem.')
if __name__=='__main__':main()
