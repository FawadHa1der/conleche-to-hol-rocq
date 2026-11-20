#!/usr/bin/env python3
"""Identity gate for reviewed reference source snapshots; not native compiler correctness."""
from pathlib import Path
import json,hashlib
ROOT=Path(__file__).resolve().parents[1]
PINS={'verification/runtime/lean-4.35.0/io.cpp': 'c8ef5d102a706d2aae710eac1f2dc9a2b6a81e5245cf5ccb36500973b32aa77f', 'verification/runtime/lean-4.35.0/ST.lean': '4a325615002a1d73094620ace32eef25d812572144e14f55b81a6f18b1ad49b0', 'verification/runtime/lean-4.35.0/LICENSE': '8b28515ffffc5c0fe2807d8ae3735b00b324d9b7ce807dd63ff6ac8922fbce7e', 'verification/runtime/lean-4.35.0/SOURCE.json': 'e71f103b9dd6b86ac53807a8a9f3ac8076bf9b0cef1eadbd6b7575a9405831f3'}
UPSTREAM={'upstream-con-leche/ConLeche/Driver/CheckPool.lean':'4ad4cacbb767efb3f23c85d59771405bd7a4b2230ab26e443e4e1d3e7a4e333c'}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for p,h in PINS.items():assert sha(ROOT/p)==h,p
for p,h in UPSTREAM.items():assert sha(ROOT.parent/p)==h,p
meta=json.loads((ROOT/'verification/runtime/lean-4.35.0/SOURCE.json').read_text())
assert meta['commit']=='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
assert (ROOT.parent/'upstream-con-leche/lean-toolchain').read_text().strip()==meta['toolchain']
st=(ROOT/'verification/runtime/lean-4.35.0/ST.lean').read_text()
assert '@[implemented_by Ref.modifyGetUnsafe]'in st and '@[implemented_by Ref.modifyUnsafe]'in st
assert 'let v ← Ref.take r\n  let (b, a) := f v\n  Ref.put r a\n  pure b'in st
cpp=(ROOT/'verification/runtime/lean-4.35.0/io.cpp').read_text()
for token in ['lean_st_ref_get','lean_st_ref_take','lean_st_ref_put','val_addr->exchange(nullptr)','lean_assert(tmp == nullptr);','lean_assert(old_a == nullptr);']:assert token in cpp,token
out={'status':'passed reviewed source identities','native_refinement_claim':False,'runtime_commit':meta['commit'],'files':PINS,'upstream_sources':UPSTREAM,'scope':'The Rocq protocol models the multi-threaded value effects of get/take/put and effective implemented_by modify/modifyGet. Reference-count increment is an explicit value stutter. Pointer ownership, allocation, C++ atomic memory semantics, task marking, machine code and IO/telemetry are not established by this identity gate.'}
(ROOT/'verification/logs/reference-source-boundary.json').write_text(json.dumps(out,indent=2)+'\n')
print('PASS pinned reference and checker source identities; native boundary remains explicit')
