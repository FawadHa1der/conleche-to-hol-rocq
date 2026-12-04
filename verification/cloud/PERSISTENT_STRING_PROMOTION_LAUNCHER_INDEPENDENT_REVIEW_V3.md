# Independent source review of the 694-module launcher V3

The frozen V3 scheduling change is source-cleared, with no blocker found.
It accepts only the ten exact hash-pinned records/logs of the observed native
ConAgua failure, then requires a fresh complete process-group scan with no
remaining group members or scan errors. The failure remains explicit and
unaccepted. The source does not retry native compilation or waive admissions.

The reviewed source is c2685a10e56da3857f248e5a43ef49d0a60fc2800a558c38e484dd3bba6fb2d1.
The candidate is c58be99d06d21503058124149db9670e645d8a6099b1c2b38dc50a54bb9c7a1b.
The author freeze is 45408890244b96e959eb77fdae73bd395b0d7b2dd36e042901dd7a4643cf0091.

I read the whole 209-line launcher, its V2-to-V3 diff, candidate, author tests,
previous root launcher selection and unchanged proof recipe. Byte comparison
confirms the proof-recipe verification prefix and complete live-group/resource/
fresh-path/spawn/terminal tail are unchanged, apart from the additional native
control rehash and recorded scheduling fields. The ordinary optimization guard
executes before assert gates, including when Python's optimizer strips asserts.
The exact request remains 50743930..., 694 modules, 577 original-origin copies
and 117 fresh compiles. Compile/kernel/reserve and admission limits are unchanged.

All ten new native pins were rehashed using repository diagnostic copies for
external original paths. The saved full six-field leader is compatible; all 165
recorded raw process-stat rows were independently checked against their structured
identity fields. The collection uses write_stdin/session 2970, exact exit 1 and
matching stdout/outcome. UTC event order is consistent. These are checks of
retained observations, not a fresh process or resource observation.

The author baseline and 25 refusal cases passed in an independent AST-only
rerun. An additional 30 refusal cases and four positive cases passed under
blocked filesystem/process/socket/lock calls while extracted nodes executed.
Additional cases cover failure/request/phase/scope mismatches, naive chronology,
optimization under optimized compilation, live members/errors, insufficient
headroom/disk, and each existing or symlink destination. The live scanner and
launcher top level were never executed. The original author harness-offset
failure and its correction remain preserved, without candidate edits.

This is an exact pinned-terminal scheduling adapter, not a generic unanchored
native auditor. Its pure predicate alone does not validate every possible JSON
shape. Fixed pre-parse SHA checks and the post-observation rehash are essential
to this narrow source clearance. It is not an atomic filesystem snapshot,
independent native audit, source/kernel certificate or proof acceptance.

No native build, tool prefix, live process table, object or actual compiler was
read or invoked by this reviewer. Root must still verify current anchors,
assign the serial slot, observe actual path/resource admission, collect the
actual exit, and audit the resulting proof evidence. All execution/readiness/
proof/full-port flags in this review remain false.
