#!/usr/bin/env python3
"""Pinned process source identity gate; source trace proofs do not imply native IO correctness."""
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parents[1]
PINS={'verification/runtime/lean-4.35.0/IO.lean': '409886ee25dd6ee5455dbb83269edbef98012dd22c5b6c45198b47514aeaca25', 'verification/runtime/lean-4.35.0/AsyncSystem.lean': '4f55caf319f26e780e01272267ec87b56f7d16c7ff68daa59d42594f5c6746e4', 'verification/runtime/lean-4.35.0/PROCESS-SOURCE.json': 'ce994f34a45ebaa8b1bf347ca7e692453ba15005f9f8ab74fcd647fc9800341a', 'verification/runtime/lean-4.35.0/io.cpp': 'c8ef5d102a706d2aae710eac1f2dc9a2b6a81e5245cf5ccb36500973b32aa77f', 'verification/runtime/lean-4.35.0/ST.lean': '4a325615002a1d73094620ace32eef25d812572144e14f55b81a6f18b1ad49b0'}
UPSTREAM={'upstream-con-leche/Main.lean': '24a07e43e1a32b76bc94038942962a8ab055fcd819916e83c74bcea0fcc5909f', 'upstream-con-leche/ConLeche/Driver/Run.lean': '60ba6cb9bfb5afe6c10f17f9786370faf50cf25cd5b8281e47e61a0a4a53638d'}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for p,h in PINS.items():assert sha(ROOT/p)==h,p
for p,h in UPSTREAM.items():assert sha(ROOT.parent/p)==h,p
meta=json.loads((ROOT/'verification/runtime/lean-4.35.0/PROCESS-SOURCE.json').read_text())
assert meta['runtime_commit']=='eb6cafb7290e8bd5f2937522d8d804f58f02bafc' and meta['upstream_identity_verified']
assert (ROOT.parent/'upstream-con-leche/lean-toolchain').read_text().strip()==meta['toolchain']
out={'status':'passed reviewed process and IO source identities','files':PINS,'upstream_sources':UPSTREAM,'native_correspondence_claim':False,'scope':'Exact accepted record count and mode; source control traces for setup, both run exception handlers, stdout/stderr flushes, drain and terminal UInt8 exit. BaseIO actions cannot raise IO.Error; fallible IO actions retain errors. Generic body range/no-early-exit obligations are explicit and discharged for the isolated accepted output phase. Full checking/telemetry/file acquisition effect composition, complete checker diagnostics, native task/memory/stream behavior and compiler linkage remain separate.'}
(ROOT/'verification/logs/process-source-boundary.json').write_text(json.dumps(out,indent=2)+'\n')
print('PASS pinned process/IO identities; native and full-body boundaries remain explicit')
