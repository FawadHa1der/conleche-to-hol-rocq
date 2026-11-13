#!/usr/bin/env python3
"""Check pinned shared string-reader definitions against exact L templates."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    targets = [('limbs_eq', 'exactLimbsEq'), ('lit_hash', 'exactLitHash'),
               ('nstr_match', '(exactNameStringMatch "limbs_eq")')]
    ids = {name: next(i for i, f in enumerate(functions) if f[0] == name) for name, _ in targets}
    parts = ' '.join(f'AguaCheckerSourcePart{i:03d}' for i in sorted({i // 32 for i in ids.values()}))
    text = f'''(** Computed equations for the exact pinned shared string readers. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaStringReadCode AguaLArenaPoolEquality AguaLArenaPoolHash AguaLArenaPoolReadback AguaLArenaPoolEqualityBytes AguaLArenaPoolHashReadback AguaLArenaNamePoolBytes AguaLArenaLimbsFunction AguaLArenaLitHashFunction AguaLArenaNameStringMatch AguaCheckerSourceProgram {parts}.
Import ListNotations X64Words AguaL AguaLArenaStringReadCode AguaLArenaPoolEquality AguaLArenaPoolHash AguaLArenaPoolReadback AguaLArenaPoolEqualityBytes AguaLArenaPoolHashReadback AguaLArenaNamePoolBytes AguaLArenaLimbsFunction AguaLArenaLitHashFunction AguaLArenaNameStringMatch.
Open Scope string_scope.
Unset Implicit Arguments.
'''
    for name, template in targets:
        text += f'''Theorem checker_{name}_definition : AguaCheckerSourceFn{ids[name]:04d}={template}.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_{name}_lookup : lookup AguaCheckerSourceProgram "{name}"=Some {template}.
Proof. rewrite <-checker_{name}_definition; vm_compute; reflexivity. Qed.
Print Assumptions checker_{name}_lookup.
'''
    text += r'''
Local Opaque AguaCheckerSourceProgram.
Theorem checker_limbs_eq_execution fuel state a b l values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "limbs_eq" [a;b;l] state=Ok (values,final) ->
  values=[if poolEq (heap state) a b l (W 0) then W 1 else W 0] /\ final=state.
Proof. apply limbs_invoke; exact checker_limbs_eq_lookup. Qed.
Theorem checker_limbs_eq_bytes fuel state a b l values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "limbs_eq" [a;b;l] state=Ok (values,final) ->
  final=state /\ (values=[W 1] <-> namePoolBytes (heap state) a l=namePoolBytes (heap state) b l).
Proof.
  intro Run; destruct (checker_limbs_eq_execution fuel state a b l values final Run) as [Values State].
  split; [exact State|rewrite Values,<-pool_eq_bytes].
  destruct (poolEq (heap state) a b l (W 0)); split; intro E; try reflexivity; discriminate.
Qed.
Theorem checker_lit_hash_execution fuel state o l values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "lit_hash" [o;l] state=Ok (values,final) ->
  values=[poolHash (heap state) o l] /\ final=state.
Proof. apply lit_hash_invoke; exact checker_lit_hash_lookup. Qed.
Theorem checker_nstr_match_execution fuel state t i pre o l h values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "nstr_match" [t;i;pre;o;l;h] state=Ok (values,final) ->
  values=[if nameStringMatchValue (heap state) t i pre o l h then W 1 else W 0] /\ final=state.
Proof.
  apply name_string_match_invoke with (eqName:="limbs_eq"); [exact checker_limbs_eq_lookup|exact checker_nstr_match_lookup].
Qed.
Print Assumptions checker_limbs_eq_bytes.
Print Assumptions checker_lit_hash_execution.
Print Assumptions checker_nstr_match_execution.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerStringRead.v').write_text(text)
    print('Generated exact shared string-reader equations.')


if __name__ == '__main__':
    main()
