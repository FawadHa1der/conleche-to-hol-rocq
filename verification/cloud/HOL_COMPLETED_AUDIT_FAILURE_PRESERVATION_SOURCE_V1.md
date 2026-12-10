# Source-only preservation of failed audit 82422

This additive worker preserves root's exact failed-audit inventory and explicit
new source controls. It is not activated. Independent source review, root source
disposition, fresh serial/resource admission and exact command assignment must
precede execution. No original inventory path is read during source preparation.

The immutable inventory `79c63de0...13760d` contains 819 members: 814 files, five
directories and 584,261,704 file bytes. It covers the entire failed job root (one
attempt, five files), activation V2, outer V2, child-audit V2 (guard-failure only),
all 794 declared inputs and the root observer source. Observation `4add016b...a921`
records collected exit-one session 82422 failing on a UTC timestamp before auditor
dispatch. No successful audit report exists. Old 42729's terminal remains lost;
accepted HOL replay remains 242 units.

The worker reuses generation3's streaming gzip/tar strategy. It strengthens path
handling with lexical checks, real canonical ancestors, single-link regular files,
opened descriptor identity and unchanged path metadata. Exact `.env` filenames
and `.env` suffixes are refused before opening. Duplicate JSON keys, nonfinite
numbers, numeric type coercions, aliases and special files are refused.

Only the five declared directories are enumerated. Their immediate child sets
must equal the frozen inventory before any listed file is read. Unlisted children
are not opened or recursively explored. Every original row must match path, hash,
kind, mode, owners, inode/device/link identity, size, mtime and ctime. Extra controls
are limited to 32 named hash-bound repository files; their plan is preserved too,
without requiring a self-hash. No auto-expansion, retry, resume, overwrite, deletion
or repair is allowed. The 819 original entries remain immutable.

At future runtime the failed receipt and activation concrete record must agree on
all 794 inputs and guard argv. The exact failed terminal, complete runner envelope
and guard-failure diagnosis are rechecked. These historical facts grant no fresh
serial admission or proof boundary.

An exclusive destination contains one PAX tar stream in one gzip envelope.
Readback checks exact membership without duplicates, file bytes/sizes, directory
kinds, modes, uid/gid, nanosecond PAX mtimes and absence of links/unexpected PAX
metadata. Full gzip readback checks CRC/size/EOF and rejects concatenated members
and trailing bytes. Tar end blocks and complete terminal zero padding are checked.
The complete inventory is compared before/after readback and after the final
report; the archive hash is rechecked. Inputs are never modified or extracted.

The inert recipe uses pinned `linux_job.py`, 2 GiB RSS, 180 seconds, 7 GiB reserve,
0.1-second sampling and `/workspace/.proof-linux/proof.lock`. Runner and worker
dispatch use exactly checked source buffers, the historical selected Python with
`-I -B`, no optimization and active override rejection. Canonical opened-source
and interpreter identities are checked before loading source. The runner enforces
the shared lock and resource policy; its cap is not an allocation reservation.

Root must freshly verify at least 9 GiB effective headroom, 2 GiB free disk,
exclusive absent output/job paths, all 231 prior groups plus every later group,
and all known launcher/control PIDs. Recipe activation, absence and resource
anchors remain null. Neither the source recipe nor historical absence creates
scheduling authority or discovers an unreported later job.

Pure tests use retained metadata, fake file/tar metadata and tiny synthetic gzip
streams in memory. They never run worker main, runner, dispatch guard, an actual
archive job or any original inventory path. Future archive success is only byte
and metadata preservation: no origin/audit/compiler/proof acceptance and
`full_port_complete=false`.
