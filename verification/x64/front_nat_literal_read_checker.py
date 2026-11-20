#!/usr/bin/env python3
"""Bind actual shared literal matching and nat literal probe to pinned source."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
HEADER=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaLiteralReadCode AguaLArenaLiteralMatch
 AguaLArenaLiteralFindCode AguaLArenaLiteralFindReady AguaLArenaLiteralFindInvoke
 AguaCheckerSourceProgram AguaCheckerStringRead @PARTS@.
Import ListNotations X64Words AguaL AguaLArenaLiteralReadCode AguaLArenaLiteralMatch
 AguaLArenaLiteralFindCode AguaLArenaLiteralFindReady AguaLArenaLiteralFindInvoke.
Open Scope string_scope.
Unset Implicit Arguments.
'''
TAIL=r'''Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_lit_match_execution fuel s t i o l h values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lit_match"[t;i;o;l;h]s=Ok(values,final)->
 values=[if literalMatchValue(W 0)(heap s)t i o l h then W 1 else W 0] /\final=s.
Proof. apply literal_match_invoke with(eqName:="limbs_eq");[exact checker_limbs_eq_lookup|exact checker_lit_match_lookup]. Qed.
Theorem checker_lit_match_str_execution fuel s t i o l h values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lit_match_str"[t;i;o;l;h]s=Ok(values,final)->
 values=[if literalMatchValue(W 1)(heap s)t i o l h then W 1 else W 0] /\final=s.
Proof. apply literal_match_invoke with(eqName:="limbs_eq");[exact checker_limbs_eq_lookup|exact checker_lit_match_str_lookup]. Qed.
Theorem checker_lit_find_execution fuel s t o l h values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"lit_find"[t;o;l;h]s=Ok(values,final)->
 values=literalFindProbe(heap s)t o l h /\final=s /\values<>[].
Proof. apply literal_find_invoke with(matchName:="lit_match")(eqName:="limbs_eq");
 [exact checker_limbs_eq_lookup|exact checker_lit_match_lookup|exact checker_lit_find_lookup]. Qed.
Print Assumptions checker_lit_match_execution.
Print Assumptions checker_lit_match_str_execution.
Print Assumptions checker_lit_find_execution.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args();source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,fs=read_program(source);indices={name:next(i for i,f in enumerate(fs)if f[0]==name)for name in ['lit_match','lit_match_str','lit_find']}
 text=HEADER.replace('@PARTS@',' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({j//32 for j in indices.values()})))
 for name,i in indices.items():
  body='exactLiteralFind "lit_match"'if name=='lit_find'else f'exactLiteralMatch(W {int(name.endswith("_str"))})"limbs_eq"'
  text+=f'Theorem checker_{name}_definition:AguaCheckerSourceFn{i:04d}={body}.\nProof. vm_compute;reflexivity. Qed.\n'
  text+=f'Theorem checker_{name}_lookup:lookup AguaCheckerSourceProgram "{name}"=Some({body}).\nProof. rewrite <-checker_{name}_definition;vm_compute;reflexivity. Qed.\n'
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontNatLiteralRead.v').write_text(text+TAIL)
 print('Generated exact pinned CLit kind0/kind1 matching and natural literal find execution.')
if __name__=='__main__':main()
