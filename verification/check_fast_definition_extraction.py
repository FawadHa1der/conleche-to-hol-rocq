#!/usr/bin/env python3
"""Validate the direct definition-object parser, including optional hints/all.

Extends the shared transcription checker's fixed binder grammar with precisely
HintsRec, retaining its exact outer/field/duplicate/progress/update checks.
"""
from pathlib import Path
import importlib.util,json
path=Path(__file__).with_name('check_fast_object_extraction.py')
spec=importlib.util.spec_from_file_location('object_transcription',path)
objects=importlib.util.module_from_spec(spec);spec.loader.exec_module(objects)
objects.CONFIG={'DefDecl':('DeclRec','.defn ⟨nm, lps, ty⟩ vl hints safety','DRDef(mkCVRec nm lps ty)vl hints safety')}
objects.READERS['scanHints']=('ScanCursorHints.scanHints','ScanCursorHintsWord.scanHints width')
parse=objects.parse_source
def definition(name):
    source=objects.FAST
    assert source.count('(hints : HintsRec)')==1
    objects.FAST=source.replace('(hints : HintsRec)','(hints : Nat)')
    try: result=parse(name)
    finally: objects.FAST=source
    assert ('hints','Nat') in result['params']
    result['params']=[(n,'HintsRec' if n=='hints' else t)for n,t in result['params']]
    result['source']=result['source'].replace('(hints : Nat)','(hints : HintsRec)')
    assert '(.regular 0)'in result['initial']
    result['initial']=result['initial'].replace('(.regular 0)','(HRRegular 0)')
    return result
objects.parse_source=definition
if __name__=='__main__':print(json.dumps(objects.check(),indent=2))
