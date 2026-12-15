# Cold Linux reconstruction on 2026-12-15

The fresh machine reported 35,743,723,520 bytes of host RAM, a 34,359,738,368
byte cgroup limit, four CPUs of quota, no swap and about 60 GiB free on the
workspace volume before installation. The live kernel admission records
also report host availability and cgroup usage for each check. All proof
jobs use the shared serial lock and keep the 7 GiB reserve.

## Installation

The [actual bootstrap](bootstrap/draft-7.sh) completed with [exit code
zero](bootstrap/exit-status). See the [unabridged log](bootstrap/install.log),
[opam switch](bootstrap/switch.export), [packages](bootstrap/installed-packages.txt)
and [two native tool inventories](bootstrap/native-receipt.json). The two
Lean installations and their Clang distributions are distinct. This run
did not compile either upstream project.

The first comparison with the [locked inventory](../../linux-full-toolchain-inventory-v1.json)
found exactly 40 different files, all Topkg 1.1.1 compiler annotations.
OCamlbuild's directory traversal can reorder the four include paths embedded
in those files. We compiled the 20 interfaces and implementations from the
verified package in a private directory, with the original argument order and
OCaml path mapping. See the [actual script](topkg/rebuild.py), [command](topkg/rebuild-command.json),
[compiler log](topkg/topkg-attempt-1.log) and [installation command](topkg/restore-command.json).
The [archive](topkg/annotation-build.tar.gz) contains the initial annotations
as well as the build. The [comparison](topkg/comparison.json) records both
sets of hashes. All 9,733 bin and lib files then matched. No opam metadata
was edited.

For a new switch at the same path, run the reusable version under the
shared proof lock from the checkout root. It verifies the complete file
set, rejects any non-annotation drift, preserves originals and rolls back
a failed replacement. An exact switch needs no compilation.

```sh
python3 -I verification/cloud/rebuild_topkg_annotations.py
```

## Recovering previously checked compiler inputs

We ran the recovery helper on a staged copy of the archived inputs from
`4eb8e4144674ef3bd4e602d5af58ac2c9b8eaf01` while the full branch was
downloading. It uses the recorded names and SHA-256 digests for omitted
source and object files. It never manufactures a command receipt. The
standard incremental runner then rechecked the four selected origins
against the live switch and the original control files.

| Group | Retrieval | Runner result | Files hashed |
| --- | --- | --- | ---: |
| Main | [log](origins/restore-main-1.log) | [one origin](origins/check-main-origins.json) | 19,580 |
| ConAgua | [log](origins/restore-agua-1.log) | [three origins](origins/check-agua-origins.json) | 20,531 |

On a new machine with the complete branch and no existing origins, run
the following from the checkout root. Omit `--restore` for a private trial.
If the directories already exist, run only the verification commands.

```sh
python3 -B verification/cloud/restore_rocq_origins.py main --restore
python3 -B verification/cloud/restore_rocq_origins.py agua --restore
base=/workspace/.proof-native
python3 -B verification/cloud/rocq_incremental.py --check-origins \
  --prefix "$base/opam/conleche-linux" --origin "$base/main-stop-cleanup-v9"
python3 -B verification/cloud/rocq_incremental.py --check-origins \
  --prefix "$base/opam/conleche-linux" --origin "$base/x64-linked-checker-v1" \
  --origin "$base/x64-anonymous-v1" --origin "$base/agua-checker-reset-guards-v12"
```

Only these origins are intended for reuse. Supporting directories can
be partial. Each new build must still compare the source and all direct
dependency objects before using any compile. Each new checked result needs
its own complete recursive audit. `full_port_complete=false`.

## HOL and layout archives

Run `python3 -B verification/cloud/restore_linux_inputs.py all` from the
checkout root for the HOL replay and the x64 layout. For a smaller selection,
use `trials`, `hol` or `x64`. Each archive is hashed before use. Existing
files must agree exactly. Two consecutive runs verified the same 3,237 files
from 15 archive groups. See [archive counts](recovered-archives.json),
[24 tests](restore-tests.log) and the [exact upstream commits](upstream.log).

The reusable Topkg helper [verified its source inputs](topkg/input-check.log)
and [left the exact switch unchanged](topkg/repeat.log). The original two
commands above performed the live repair. The consolidated helper's
replacement and rollback paths were exercised with an isolated test switch.

The original remaining100 command also pins the loose Debian HOL Light
source archive. The updated `all` and `hol` modes fetch this archive over
HTTPS if absent and verify the recorded digest before writing. An existing
file must match. A download into a separate empty directory matched the
initial copy byte for byte. The [updated result](recovered-with-hol-source.json)
retains every previous archive count and includes this input. The
[extended test suite](restored-suite.log) passed 41 tests.
