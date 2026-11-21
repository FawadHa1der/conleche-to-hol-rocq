#!/usr/bin/env python3
"""Bind complete shared natural/string literal pushes to exact pinned source syntax."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
HEADER=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaLiteralPushCode AguaLArenaLiteralPushInvoke AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaCheckerSourceProgram AguaCheckerSourcePart029.
Import ListNotations X64Words AguaL AguaLArenaLiteralPushCode AguaLArenaLiteralPushInvoke AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation.
Open Scope string_scope.
Unset Implicit Arguments.
'''
TAIL=r'''Definition literalSourcePush(stringKind:bool):=if stringKind then "lit_push_str" else "lit_push".
Definition literalSourceKind(stringKind:bool):=if stringKind then W 1 else W 0.
Theorem checker_literal_push_persistent stringKind fuel s o l h j d dd values final persistent scratch:
 LiteralRawStore(heap s)false persistent scratch->h=literalRawHash(literalSourceKind stringKind,poolWords(heap s)o l)->
 literalRawProbe(literalSourceKind stringKind)(heap s)(W 0)o l=[W 0;W 0;j;d]->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(literalSourcePush stringKind)[W 0;o;l;h;j]s=Ok(values,final)->
 values=[count(constructorSchema CLit)(heap s)(W 0)] /\locals final=locals s /\LiteralRawStore(heap final)false
 (push literalRawEq persistent(literalSourceKind stringKind,poolWords(heap s)o l)dd(decode(makeHandle(constructorSchema CLit)(W 0)(count(constructorSchema CLit)(heap s)(W 0)))))scratch.
Proof.
 intros Rel Hash Probe Run;eapply literal_push_persistent;[exact Rel|exact Hash|exact Probe| |exact Run].
 destruct stringKind;[exact checker_lit_push_str_lookup|exact checker_lit_push_lookup].
Qed.
Theorem checker_literal_push_scratch stringKind fuel s o l h j d dd values final on persistent scratch:
 LiteralRawStore(heap s)on persistent scratch->h=literalRawHash(literalSourceKind stringKind,poolWords(heap s)o l)->
 literalRawProbe(literalSourceKind stringKind)(heap s)(W 1)o l=[W 0;W 0;j;d]->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(literalSourcePush stringKind)[W 1;o;l;h;j]s=Ok(values,final)->
 values=[count(constructorSchema CLit)(heap s)(W 1)] /\locals final=locals s /\LiteralRawStore(heap final)on persistent
 (push literalRawEq scratch(literalSourceKind stringKind,poolWords(heap s)o l)dd(decode(makeHandle(constructorSchema CLit)(W 1)(count(constructorSchema CLit)(heap s)(W 1))))).
Proof.
 intros Rel Hash Probe Run;eapply literal_push_scratch;[exact Rel|exact Hash|exact Probe| |exact Run].
 destruct stringKind;[exact checker_lit_push_str_lookup|exact checker_lit_push_lookup].
Qed.
Print Assumptions checker_literal_push_persistent.
Print Assumptions checker_literal_push_scratch.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args();source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,fs=read_program(source);text=HEADER
 for name,kind in [('lit_push',0),('lit_push_str',1)]:
  i=next(i for i,f in enumerate(fs)if f[0]==name)
  text+=f'Theorem checker_{name}_definition:AguaCheckerSourceFn{i:04d}=completeLiteralPush(W {kind}).\nProof. vm_compute;reflexivity. Qed.\n'
  text+=f'Theorem checker_{name}_lookup:lookup AguaCheckerSourceProgram "{name}"=Some(completeLiteralPush(W {kind})).\nProof. rewrite <-checker_{name}_definition;vm_compute;reflexivity. Qed.\n'
  text+=f'Print Assumptions checker_{name}_definition.\n'
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLiteralPush.v').write_text(text+TAIL)
 print('Generated original complete lit_push/lit_push_str source identities.')
if __name__=='__main__':main()
