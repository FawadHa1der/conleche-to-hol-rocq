# Compact Linux compile evidence

Five retries contained mostly identical sources and compiler metadata.
The [comparison](summary.json) found 43,075,790 bytes in the five
full tar archives and 3,627,339 bytes in their replacements, a 91.58%
reduction. Both representations exclude object files. Successful new
objects are stored separately with each build. No archive depends on
another retry. Each uses the same [full base](../agua-pending-erec-suffix-v4/build.tar.gz).

The [verification](verify.log) restored all five builds in temporary
directories. For each one we compared every non-object file and mode
against the original full tar and checked the restored tree against
the live build, including timestamps. The [original archive
digests](full-archives.sha256) describe those comparison inputs.
Only the smaller retries are required for a normal restore.

From the repository root with Python 3.11 or later, verify all five
reconstructions and the [13 unit tests](tests.log) with

```sh
cd verification/cloud
python3 -B evidence/rocq-retry-archive-v1/verify.py
python3 -B -m unittest -v test_rocq_diagnostic_archive
```

For a single build, use the corresponding digest from summary.json
and a fresh destination. For example, restore the 2,117-module build
from verification/cloud with

```sh
base=evidence/agua-pending-erec-suffix-v4/build.tar.gz
retry=evidence/agua-pending-erec-suffix-v9/build.retry.xz
hash=$(python3 -B -c "import json; print(json.load(open('evidence/rocq-retry-archive-v1/summary.json'))['retries'][-1]['archive_sha256'])")
parent=$(mktemp -d)
python3 -B rocq_diagnostic_archive.py --base "$base" restore "$retry" --sha256 "$hash" --into "$parent"
```

The decoder checks the manifest, base digest, path and content bounds,
individual file hashes, plan, source pins, dependency markers, commands,
local receipts and compiler accounting. It does not execute the
archived proof sources or follow paths from receipts. For reuse, supply
the separate object archives and original dependencies, then recheck
with the incremental runner. Only a successful recursive audit can
extend the checked endpoints. `full_port_complete=false`.
