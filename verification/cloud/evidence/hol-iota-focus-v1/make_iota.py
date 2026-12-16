"""Two common repairs from earlier reviewed diagnostics, preserving all statements."""
from pathlib import Path
import difflib
import diagnose_iota as d

source=d.prepare_common()
rows,providers,plan,files=source[:4]
target=d.DIR/'candidates'
target.mkdir(exist_ok=True)
for i in (120,121):
    u=d.UNITS[i]
    filename=u.lower()+'.ml'
    original=files[filename].decode()
    if i==120:
        old='MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE]'
        new='''MATCH_ACCEPT_TAC(REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
      (SPEC `SourceMemoInfer` SOURCE_KNOT_UNARY_FAMILY_MONOTONE))'''
        assert original.count(old)==2
    else:
        old='LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_PIN_ARGS;'
        new='''LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PIN_ARGS;'''
        assert original.count(old)==1
    result=original.replace(old,new)
    assert result.replace(new,old)==original
    d.bindings(rows[i-1],result,plan,original)
    path=target/filename
    path.write_text(result)
    (target/(filename+'.diff')).write_text(''.join(difflib.unified_diff(original.splitlines(True),result.splitlines(True),fromfile='staged/'+filename,tofile='candidate/'+filename)))
    print(i,d.sha(path))
for case in ('120-head','120','121','both','all'):
    _,_,trial=d.assemble(case,source,True,target,True)
    print(case,trial['replacements'])
