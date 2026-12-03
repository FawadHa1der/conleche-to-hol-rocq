"""Read-only fixed force controls/proof recipe review. No compilation or HOL request."""
from pathlib import Path
import argparse,hashlib,importlib.util,json
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);ap.add_argument('--live-readback',action='store_true');a=ap.parse_args();out=Path(a.output);assert not out.exists()
P=L/'hol-native-promise-force-unresolved-direct-recipe-v1.json';recipe=json.loads(P.read_text())
assert recipe['reviewer']['sha256']==sha(__file__)
V=Path(recipe['validator']['path']);assert sha(V)==recipe['validator']['sha256']
s=importlib.util.spec_from_file_location('force_recipe_validator',V);v=importlib.util.module_from_spec(s);s.loader.exec_module(v)
r=v.static(recipe,live=a.live_readback);r.update(recipe_sha256=sha(P),reviewer_sha256=sha(__file__),validator_sha256=sha(V))
out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(dict(status=r['status'],output=str(out),sha256=sha(out)),indent=2))
