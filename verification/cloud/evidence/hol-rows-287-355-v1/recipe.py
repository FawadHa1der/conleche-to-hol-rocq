"""Reconstruct the source-only recipe from the catalogue and original equations."""
import json
import review as r

rows = r.read(r.sources.PLAN, 'aee92daa2b854e9c0c8f1218bd8cf7ea224ab9422ffe10e081ee3a03b3cdcdf5')['ordered_units']
seen = [x['unit'] for x in rows[:286]]
extras = {dep for row in rows[286:355] for dep in row['dependency_units']}
available = seen + sorted(extras - {row['unit'] for row in rows}) + ['Native_post_export_audit', 'Native_post_end']
plan, files, units, opens, control = r.recipe(available, 355)
out = dict(first=287, last=355, sources=len(opens), units=len(units),
           exports=len(plan['expected_exact_exports']),
           declarations=len(plan['expected_exact_declaration_bindings']),
           plan_sha256=r.digest(files['knot-plan.json']),
           observer_sha256=r.digest(files[r.AUDITOR.lower()+'.ml']),
           continuation_sha256=r.digest(control),
           preview_only=True, source_only=True, predecessor_checked=False,
           proof_acceptance=False, full_port_complete=False)
r.require(out == json.loads((r.CLOUD/'evidence/hol-nat-runner-v1/preview.json').read_bytes()),
          'source recipe differs from runner preview')
print(json.dumps(out, indent=2))
