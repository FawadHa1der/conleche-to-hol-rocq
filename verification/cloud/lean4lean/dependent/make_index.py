"""Build a self-contained, searchable guide to the named Rocq queries."""
import argparse
import json
from pathlib import Path
import re

from review_all import HERE, ROOT, RUNS

REVISION = "2160eafc215262088f20121bc18ca849cbbfd265"
REPO = f"https://github.com/FawadHa1der/conleche-to-hol-rocq/blob/{REVISION}/"
FEATURED = [
    "Injectivity.empty_injectivity", "Injectivity.pure_injectivity",
    "Double.double_pure", "NestClassPure.classify_pure_mixed",
    "TraceBoundary.trace_exact", "EliminationExact.elimination_family",
    "EliminationWitness.witness_exact", "Spectrum.recursor_one_test",
    "CollapseTest.church_test", "CollapseTest.sort_test",
    "Unbounded.unbounded_recursor", "GenericRank.projections_raw_exact",
    "Spectrum.selector_spectrum", "StrengthCompile.compileTyped_exact",
    "NestClassResult.precise_source", "EquationsCached.CachedTrial.cached_first",
]
DECL = re.compile(
    r"^[ \t]*(?:(?:Local|Global|Program) )?(?:Definition|Theorem|Corollary|Lemma|Fact|Remark|"
    r"Example|Proposition|Fixpoint|Inductive|Record|Combined Scheme|Scheme) ([\w']+)", re.M
)


def records():
    rows = {}
    for part, audit, _ in RUNS:
        m = json.loads((HERE / part / "pins.json").read_bytes())
        for source in m["files"]:
            if source["namespace"] != "Joint":
                continue
            path = ROOT / source["path"]
            text = path.read_text(encoding="utf-8")
            starts = {}
            for match in DECL.finditer(text):
                starts.setdefault(match[1], []).append(match.start())
            for name in m["assumptions"][path.stem]:
                key = path.stem + "." + name
                bare = name.split(".")[-1]
                positions = starts["Good" if key == "EquationsNorm.Good_ind" else bare]
                if len(positions) != 1:
                    raise ValueError((key, positions))
                pos = positions[0]
                line = text.count("\n", 0, pos) + 1
                url = source["path"] + f"#L{line}"
                row = rows.setdefault(key, [key, url, []])
                if row[1] != url:
                    raise ValueError(key)
                row[2].append(audit)
    if len(rows) != 1158 or set(FEATURED) - rows.keys():
        raise ValueError((len(rows), set(FEATURED) - rows.keys()))
    return [rows[k] for k in FEATURED + sorted(rows.keys() - set(FEATURED))]


PAGE = """<!doctype html>
<html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>LeanPort · Kernel audit index</title>
<style>
*{box-sizing:border-box}
body{max-width:1060px;padding:24px;margin:0 auto;color:#162e3e;background:#faf9f5;font:16px/1.55 system-ui,sans-serif}
header{border-top:4px solid #05665e;padding-top:15px}
small,th{color:#345565;font-weight:650;font-size:.78rem;letter-spacing:.08em;text-transform:uppercase}
h1{font:clamp(30px,5vw,50px)/1.12 Georgia,serif;letter-spacing:-.03em;margin:.32em 0}
p{max-width:77ch}a{color:#06605b;text-underline-offset:3px}
label{display:flex;flex-direction:column;font-size:14px;font-weight:600;gap:4px}
form{display:flex;flex-wrap:wrap;gap:15px;background:#e6eeea;padding:18px;margin:26px 0 16px}
label:first-child{flex:1 1 260px}
input,select,button{font:inherit;font-weight:400;font-size:16px;padding:10px 12px;border:1px solid #849697;border-radius:4px;background:white;color:inherit}
button{background:#104d4c;color:white;align-self:end;cursor:pointer}button:disabled{opacity:.45}
table{border-collapse:collapse;width:100%;margin:12px 0 18px}
td,th{border-bottom:1px solid #d9e1dd;text-align:left;padding:10px 6px;vertical-align:top}
td:first-child{font:15px/1.55 ui-monospace,monospace;overflow-wrap:anywhere}
td:last-child{font-size:14px;color:#345565}
nav{display:flex;align-items:center;gap:12px;flex-wrap:wrap}
@media(max-width:620px){body{padding:14px}td:first-child{font-size:13px}td:last-child{font-size:12px}}
</style>
<header><small>LeanPort in Rocq &nbsp; / &nbsp; Research audit</small>
<h1>Dependent conversion</h1>
<p>Find a checked statement by module, name or audit. The first 16 entries are suggested starting points. Each link opens the exact source line on GitHub at revision 2160eafc2.</p>
<nav><a href="@@REPO@@verification/cloud/lean4lean/dependent/README.md">Scope</a>
<a href="@@REPO@@verification/cloud/lean4lean/dependent/PROOF.md">Proof guide</a>
<a href="@@REPO@@verification/cloud/lean4lean/dependent/APPLICATIONS.md">Applications</a></nav></header>
<form id="controls"><label>Search 1,158 named queries<input id="q" type="search" placeholder="e.g. injectivity or selector" autocomplete="off"></label>
<label>Replay<select id="audit"><option value="">All four audits</option>
<option>injectivity</option><option>observers</option><option>collapse</option><option>spectrum</option>
</select></label><button type="reset">Clear</button></form>
<div role="status" id="count"></div>
<table><thead><tr><th scope="col">Joint module and query</th><th scope="col">Included in</th></tr></thead><tbody id="rows"></tbody></table>
<nav><button type="button" id="prev">Previous</button><button type="button" id="next">Next</button></nav>
<p>These are the named assumption checks, a subset of the recursively checked declarations.
Read hypotheses in the file, including the surrounding section. Good_ind links to the inductive that generates it. The four replays overlap.</p>
<script>
"use strict";
const items=@@DATA@@;
const byId=id=>document.getElementById(id), size=40;
let page=0;
function show() {
  const words=byId("q").value.toLowerCase().trim().split(/\\s+/), audit=byId("audit").value;
  const chosen=items.filter(([name,path,tests])=>
    (!audit||tests.includes(audit))&&words.every(word=>name.toLowerCase().includes(word)));
  const start=page*size, shown=chosen.slice(start,start+size);
  byId("count").textContent=chosen.length?(start+1)+"–"+(start+shown.length)+" of "+chosen.length+" queries":"No matching queries";
  byId("prev").disabled=page===0;
  byId("next").disabled=start+size>=chosen.length;
  byId("rows").replaceChildren(...shown.map(([name,path,tests])=>{
    const tr=document.createElement("tr"), a=document.createElement("a");
    a.href="@@REPO@@"+path; a.textContent=name;
    tr.insertCell().append(a);
    tr.insertCell().textContent=tests.join(" · ");
    return tr;
  }));
}
function restart(){page=0;show()}
byId("controls").onsubmit=e=>e.preventDefault();
byId("controls").onreset=()=>setTimeout(restart,0);
byId("q").oninput=restart; byId("audit").onchange=restart;
function turn(delta){page+=delta;show();byId("controls").scrollIntoView()}
byId("prev").onclick=()=>turn(-1); byId("next").onclick=()=>turn(1);
show();
</script></html>
"""


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    data = json.dumps(records(), separators=(",", ":")).replace("<", r"\u003c")
    page = PAGE.replace("@@REPO@@", REPO).replace("@@DATA@@", data)
    target = HERE / "index.html"
    if args.check:
        if target.read_bytes() != page.encode():
            raise SystemExit("Regenerate index.html")
    else:
        target.write_bytes(page.encode())


if __name__ == "__main__":
    main()
