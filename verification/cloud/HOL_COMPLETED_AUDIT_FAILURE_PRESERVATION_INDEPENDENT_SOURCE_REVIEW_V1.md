# Independent source review of failed-audit preservation

Source review passed for worker `d5805c077661073e08779e726f5afc00bff6d9a0c89aecf660be81278397096f`,
controls `e08d918d0ceff984c610eb0e21092c33edc12011b33d2b9e42ee62fc29e4c850`
and inert recipe `788d47c9663fd9296daaa75315375033a2fd76e71cc3a46f41a91e3e10972281`.
This review establishes source consistency only. It neither activates the worker
nor attests that an archive exists. All acceptance/authorization flags remain false.

The exact root inventory has 819 unique members: 814 single-link regular files,
five directories and 584,261,704 file bytes. Every one of the 795 retained controls
is represented, including the 794 declared failed-audit inputs. Four complete
root prefixes and the original outside controls are retained. The worker compares
each of the five directories' immediate child sets before opening listed files;
it never recursively explores unlisted children. The fixed inventory cannot be
silently expanded, reduced or replaced by a new discovery result. Nine explicit
repository source controls and their non-self-hashing plan extend the archive to
829 members and the runner input map to 824 files.

The worker's complete source and changes from the prior generation3 preserver
were read. `need`, `save` and `complete_gzip` have identical function ASTs. The
changed inventory and file readers strengthen canonical absolute paths, all real
ancestors, exact `.env`/suffix/component refusal, regular single-link files, strict
duplicate-free JSON and integer metadata. Open file descriptors and their paths
must retain device/inode/mode/owner/link/size/mtime/ctime identities before and
after reading. Runtime checks bind the exact 794-input receipt/concrete map,
collected exit-one session 82422, full combined transcript bytes and pinned guard
failure. Old session 42729 remains uncollected; accepted HOL replay remains 242.

The archive is exclusively created in a new destination and never extracted.
Readback checks complete nonduplicate tar membership, kinds, file sizes and
hashes, modes, uid/gid, nanosecond PAX mtimes and absence of links or unexpected
PAX fields. Complete gzip decompression verifies CRC/size/EOF and refuses extra
members or trailing bytes. Exact terminal zero padding is checked. All original
and added source identities are rechecked before archive writes, after readback
and after the final preservation report, together with the archive hash. Future
`whole_generation_preserved=true` means byte/metadata preservation only; the report
keeps origin reuse, proof and full-port acceptance false.

The entire 1,684-token runner command was independently reconstructed from the
finite map, four outputs and worker argv. Both runner and worker use the same
hash-checked-buffer dispatch guard with exact selected interpreter identity,
`-I -B`, no optimization, active override rejection and canonical opened-source
checks. `linux_job.py` receives exactly 2 GiB RSS, 180 seconds, 7 GiB reserve and
the shared `/workspace/.proof-linux/proof.lock`; its default sample interval is
0.1 seconds. The recipe requires a fresh 9 GiB headroom / 2 GiB free-disk admission.
The Python executable is separately identity-checked by the guard and recorded/
rechecked by linux_job; it is not one of the 824 declared archived input files.

Independent checks passed: seven positive and 62 refusal fixtures exercised only
ten AST-selected pure functions with retained metadata, fake tar metadata and
synthetic gzip bytes in memory. Main, file IO helpers, guard and runner were never
executed. The retained 231-group absence was checked by the reviewed pure stat
parser: all 28 raw observations agree with their structured rows, no predecessor
group appears and all ten recorded control PIDs are absent. This is verification
of a recorded boundary, not a current process scan. All 20 author manifest entries
and the final freeze/recipe bindings were rehashed as repository sources/metadata;
none of the inventoried original paths or runtime executable paths was opened.

One initial reviewer recipe check incorrectly expected the selected interpreter
inside the declared archive input map. It failed with a KeyError before emitting
a result. The draft checker and failure are preserved. The corrected checker
verifies the explicit executable identity separately and passes; no author source
or frozen inventory changed. An earlier exploratory metadata shape query also
failed when it treated integer group IDs as dictionaries; it changed no files and
was corrected before the retained-metadata checker was written.

Before execution, root must issue the separate source disposition and freshly
verify canonical interpreter/source identities, clear active overrides, exclusive
destinations, resources, all 231 predecessor groups plus every later actual job,
and every known control PID. The worker's historical checks and inert recipe are
not that admission. Afterward root must collect the actual preservation terminal
and independently review the whole archive and unchanged inventories. Source-only
review does not relax those requirements, authorize retry of the failed audit,
or advance any proof boundary.
