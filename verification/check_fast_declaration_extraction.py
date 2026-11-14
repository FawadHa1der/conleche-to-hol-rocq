#!/usr/bin/env python3
"""Direct source transcription for five completed declaration object parsers."""
from pathlib import Path
import importlib.util,json
path=Path(__file__).with_name('check_fast_object_extraction.py')
spec=importlib.util.spec_from_file_location('object_transcription',path)
objects=importlib.util.module_from_spec(spec);spec.loader.exec_module(objects)
objects.CONFIG={
 'AxiomDecl':('DeclRec','.ax ⟨nm, lps, ty⟩ isUns','DRAx(mkCVRec nm lps ty)isUns'),
 'ThmDecl':('DeclRec','.thm ⟨nm, lps, ty⟩ vl','DRThm(mkCVRec nm lps ty)vl'),
 'OpaqueDecl':('DeclRec','.opaq ⟨nm, lps, ty⟩ vl isUns','DROpaque(mkCVRec nm lps ty)vl isUns'),
 'QuotDecl':('DeclRec','.quot ⟨nm, lps, ty⟩ kind','DRQuot(mkCVRec nm lps ty)kind'),
 'IndDecl':('DeclRec','.ind types ctors recs','DRInd types ctors recs'),
}
for kind in ['IndCtor','IndType','IndRec']:
 objects.READERS['scan'+kind+'s']=('ScanCursor'+kind+'List.scan'+kind+'s','ScanCursor'+kind+'ListWord.scan'+kind+'s width')
if __name__=='__main__':print(json.dumps(objects.check(),indent=2))
