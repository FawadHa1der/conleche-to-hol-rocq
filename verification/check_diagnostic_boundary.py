#!/usr/bin/env python3
"""Source identity gate for the exact CLI verdict and diagnostic refinements."""
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parents[1]
PINS={'upstream-con-leche/Main.lean': '24a07e43e1a32b76bc94038942962a8ab055fcd819916e83c74bcea0fcc5909f', 'upstream-con-leche/ConLeche/Driver/Run.lean': '60ba6cb9bfb5afe6c10f17f9786370faf50cf25cd5b8281e47e61a0a4a53638d', 'upstream-con-leche/ConLeche/Cached/Installed.lean': '865db57afba8bc168d14b1653c5e1edfc0404f97ee5d21595f8216b3a3cf64f6', 'upstream-con-leche/ConLeche/Kernel/Core.lean': 'd619e0f34e2356fe7bf52211603b441521304fd6f0bfd65ada93fb25d3518264', 'upstream-con-leche/ConLeche/Kernel/CheckerBase.lean': 'b4c851dafc64e20d97c45e975c33d305d3b312ccbc4009979016b5fafce33154', 'upstream-con-leche/ConLeche/Kernel/Name.lean': 'a686507d5d5dfeff2f5c0fc16c1a4827ce52c7524617974f7031b2657e8e1f75'}
for p,h in PINS.items():assert hashlib.sha256((ROOT.parent/p).read_bytes()).hexdigest()==h,p
out={'status':'passed reviewed diagnostic source identities','upstream_sources':PINS,'scope':'SourceCheckError preserves the source three failure constructors and fuel-exhaustion decline. SourcePendingError retains complete And-pin and indexed-collector payloads. SourceDiagnosticGuards restores actual header/value syntactic guard messages and proves exact indexed-checker erasure. SourceCliVerdict distinguishes help from checked-input acceptance; SourceCliParseDiagnostic uses the actual parser failure and checked renderer. Full core/declaration/inductive checker diagnostic propagation and full IO/body composition remain open.','native_correspondence_claim':False}
(ROOT/'verification/logs/diagnostic-source-boundary.json').write_text(json.dumps(out,indent=2)+'\n')
print('PASS pinned diagnostic sources; remaining full payload/IO boundaries explicit')
