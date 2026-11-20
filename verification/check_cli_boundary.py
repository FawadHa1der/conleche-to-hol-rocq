#!/usr/bin/env python3
"""Pinned CLI/library source identity gate; not a native execution proof."""
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parents[1]
PINS={'verification/runtime/lean-4.35.0/StringSlice.lean': 'a96d590d6fe8328167b9867de39112af96446cc8426351278b85d87a7040b7c1', 'verification/runtime/lean-4.35.0/StringSearch.lean': 'd3c892c7a01d61b0ceff64ff7d1ab6c21500fb8a609eb3be70d368b4f33a596e', 'verification/runtime/lean-4.35.0/CharBasic.lean': 'eb172f2a018dae3fcfe1f1d13d3a20f95604781e2cd9d2fee496e35141c5b2fe', 'verification/runtime/lean-4.35.0/CLI-SOURCE.json': 'b119f3d9dc6fc5dd548c3fa8069bea54734bb42cecff85e9e426812cbc131d01'}
UPSTREAM={'upstream-con-leche/Main.lean': '24a07e43e1a32b76bc94038942962a8ab055fcd819916e83c74bcea0fcc5909f', 'upstream-con-leche/ConLeche/Driver/Run.lean': '60ba6cb9bfb5afe6c10f17f9786370faf50cf25cd5b8281e47e61a0a4a53638d', 'upstream-con-leche/ConLeche/Driver/CheckPool.lean': '4ad4cacbb767efb3f23c85d59771405bd7a4b2230ab26e443e4e1d3e7a4e333c'}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for p,h in PINS.items():assert sha(ROOT/p)==h,p
for p,h in UPSTREAM.items():assert sha(ROOT.parent/p)==h,p
meta=json.loads((ROOT/'verification/runtime/lean-4.35.0/CLI-SOURCE.json').read_text())
assert meta['runtime_commit']=='eb6cafb7290e8bd5f2937522d8d804f58f02bafc' and meta['upstream_identity_verified']
assert (ROOT.parent/'upstream-con-leche/lean-toolchain').read_text().strip()==meta['toolchain']
out={'status':'passed reviewed CLI and library source identities','files':PINS,'upstream_sources':UPSTREAM,'native_correspondence_claim':False,'scope':'SourceCliNat follows pinned Slice.isNat/toNat? including underscore separators and is connected to the checked UTF8 iterator. SourceCliArgs follows argument ordering, early errors and help precedence. SourceDriverPhases follows jobs<=1 and max 1 jobs partition selection. SourceCliRun consumes those configurations over observed file chunks. Physical file/IO/process execution and complete rendered checker diagnostics remain separate.'}
(ROOT/'verification/logs/cli-source-boundary.json').write_text(json.dumps(out,indent=2)+'\n')
print('PASS pinned CLI/library identities; native boundary remains explicit')
