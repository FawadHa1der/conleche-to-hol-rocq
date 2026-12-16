# Compiler receipt checks

The [profile](stats-before.txt) of 5,511 reused and newly compiled
modules found 285,189 realpath calls. Receipt input paths recur for
compiler controls and direct imports. The candidate resolves each
spelling once for an Origins instance. It revalidates all mappings
at every origin recheck, including aliases that point to identical
content. Every requested digest still has to match and every recorded
file is hashed again at recheck. Metadata is parsed from the exact
byte sequence checked against its digest. No cache survives the run.

Two runs per version in revised, previous, previous, revised order
gave the [unprofiled measurements](timings.json) below. All four
returned byte-identical summaries for 65,578 files and no missing
markers. The old and new drivers are identified by SHA-256. The
[second profile](stats-after.txt) is separate from the timings.
This measures one warm compiler archive on this machine.

| Origin inspection | Wall times in seconds | Mean |
| --- | --- | ---: |
| Previous | 12.50, 13.53 | 13.01 |
| Revised | 10.56, 9.84 | 10.20 |

[157 tests](tests.log) include changed contents, mismatched expected
hashes, symlink retargeting, removed files and altered metadata.
The trial only reads compiler inputs. The recursive checker, admission
limits and approval boundaries stay unchanged. `full_port_complete=false`.
