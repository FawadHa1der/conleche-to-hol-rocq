# HOL rows 111 to 166 and the disk check

The [35 tests](tests.log) cover the new core tactics against the
[passing focused replay](../hol-core-focus-v1/review-e.json) and
source inverses, declarations and omission checks. Row 114 retains
the earlier nine WHNF proofs and adds the memo specialization in a
separate pinned file. It still needs a successful replay.

The [driver](driver.log) checked the exact row 110 predecessor. It
staged 56 sources, 320 exports, 154 declarations, three types, six
witnesses and 27 set constants. The unchanged 8 GiB disk guard
refused the run before the first command. The [archive](build.tar.gz)
has the original plan and incomplete result with 3,114 inputs and
an empty command log. No proof ran in this attempt.

For the retry, [idle_lean.py](idle_lean.py) checked all extracted
entries against the local pinned archives and both original installation
inventories under the install lock. Neither extraction was an input to
this run. The [cache record](cache-terminal.json) shows 36,228 entries
verified and free space increasing from 3,550,375,936 to 9,984,450,560
bytes. The original downloads, wrapper and metadata are retained.
To restore both distributions before native work, run the installer
from the checkout with sufficient free space for the two extractions.

```sh
python3 -B verification/cloud/install-native-tools.py
```

The installer rechecks the cached archive digests, extracted inventory
and native binaries. The [retry](../hol-rows-111-166-v2/) uses a fresh
build directory and the same disk requirement.
`full_port_complete=false`.
