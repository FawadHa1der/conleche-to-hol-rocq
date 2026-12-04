"""Source-only catalog construction; no artifact registry/capability/runtime audit."""
import sys
sys.dont_write_bytecode = True
import hashlib
import importlib.util
import json
from pathlib import Path

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
CONTRACT = CLOUD / 'native_helper_artifact_contract_v1.py'
EXPECTED = '30b4c9c2b86e1991a2f5328d7200aa133debde9a0bcc3da6bc0eedb515860f69'
if hashlib.sha256(CONTRACT.read_bytes()).hexdigest() != EXPECTED:
    raise RuntimeError('unreviewed contract source')
spec = importlib.util.spec_from_file_location('source_catalog_only', CONTRACT)
module = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = module
spec.loader.exec_module(module)
ROWS = [
    ('conleche', 'con-leche', 'con-leche-source-inventory.json', 'f088528b30af5e866ad998f6f78a4257b84cae267aa738c2b17aa9bf3a647c36'),
    ('conagua', 'con-agua', 'con-agua-source-inventory.json', 'fdcb61b9a5433c409e8b70871ca791206855c9e514c558bd93ec33aae3e38e1b'),
    ('kraken', 'con-agua/.lake/packages/Kraken', 'kraken-source-inventory.json', '0d235d72f627ee4a6913f2b8f7c7cc501fe44e09b3c25a95ed8ed4ca95db96cb'),
]
inputs = {}
for key, rel, filename, expected in ROWS:
    raw = (CLOUD / 'evidence/native-staging-v1' / filename).read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected:
        raise RuntimeError('source inventory changed')
    inventory = json.loads(raw)
    source_root = Path('/workspace/.proof-native/native-builds/v1') / rel
    inputs[key] = {
        'root': 'STAGED/' + rel,
        'config': (source_root / 'lakefile.toml').read_bytes(),
        'inventory': inventory,
        'sources': {path: (source_root / path).read_bytes() for path in inventory if path.endswith('.lean')},
    }
observations = []
for version, keys in [('4.35.0', ['conleche']), ('4.37.0-nightly-2026-10-20', ['conagua', 'kraken'])]:
    catalog = module.Catalog(version, {key: inputs[key] for key in keys}, [])
    observations.append({'packages': keys, 'libraries': len(catalog.libraries), 'source_owned_modules': len(catalog.modules)})
if hashlib.sha256(CONTRACT.read_bytes()).hexdigest() != EXPECTED:
    raise RuntimeError('contract changed during source-only construction')
print(json.dumps({
    'source_catalog_construction_only': True,
    'contract_sha256': EXPECTED,
    'observations': observations,
    'actual_registry_instantiated': False,
    'actual_capability': None,
    'actual_artifacts_or_tool_inventory_read': False,
    'actual_audits_builds_clones_or_locks': False,
    'runtime_acceptance': False,
    'full_port_complete': False,
}, indent=2, sort_keys=True))
