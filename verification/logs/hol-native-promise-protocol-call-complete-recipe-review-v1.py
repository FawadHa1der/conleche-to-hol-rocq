"""Read-only fixed combined recipe review. Does not invoke any compiler or proof."""
from pathlib import Path
import argparse,hashlib,importlib.util,json
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--recipe-sha256',required=True);ap.add_argument('--output',required=True);ap.add_argument('--live-readback',action='store_true');args=ap.parse_args();out=Path(args.output);assert not out.exists()
P=L/'hol-native-promise-protocol-call-complete-recipe-v1.json';assert sha(P)==args.recipe_sha256;recipe=json.loads(P.read_text())
assert sha(__file__)==recipe['reviewer']['sha256']
v=Path(recipe['validator']['path']);assert sha(v)==recipe['validator']['sha256'];spec=importlib.util.spec_from_file_location('call_complete_recipe_validator',v);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
r=m.static(recipe,live=args.live_readback);r.update(recipe_sha256=sha(P),reviewer_sha256=sha(__file__),validator_sha256=sha(v),orchestrator_sha256=recipe['orchestrator']['sha256'],no_compiler_proof_fifo_signal_or_parent_action=True)
out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(dict(status=r['status'],report=str(out),sha256=sha(out)),indent=2))
