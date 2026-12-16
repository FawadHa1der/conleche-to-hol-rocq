"""Exercise only the checked source selectors. No archive, predecessor or build access."""
import re
import json
from pathlib import Path
import diagnose_batched as app
from diagnose_batched import src,ext,diag
def source_only():
    pins={}
    rows,_,providers=diag.source_plan(pins)
    external={u for row in rows[110:137] for u in row['dependency_units']}-{r['unit'] for r in rows}
    prior=sorted({r['unit'] for r in rows[:110]}|external)
    plan=src.select(111,137,prior+[ext.knot.ARITH_UNIT,ext.knot.TERMINAL],pins)
    files={r['unit'].lower()+'.ml':ext.stage_source(r) for r in plan['ordered_sources']}
    ext.wildcards.stage(plan,files)
    return rows,providers,plan,files,pins
if __name__=='__main__':
    source=source_only()
    for case in app.CASES:
        try:
            x=app.select(case,source,source[4].copy())
            print(case,len(x[0]),len(x[1]),x[2]['prerequisite_exports'])
        except (Exception,SystemExit) as e:
            print(case,type(e),e)
