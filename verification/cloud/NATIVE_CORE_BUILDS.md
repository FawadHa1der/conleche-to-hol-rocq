# Prepared first two Lean builds

`native-core-build-plan-v1.json` contains the exact argument arrays for the
standalone con-leche default build, followed by the con-agua default build.
They have not run. The frozen worker is
`evidence/native-core-worker-source-v1/build_native_lean_core-frozen-v1.py`,
SHA256 `f858d008d70dd93310332ecf31040f1ac9b18c3e8d22e1cbef8e898c65c4af88`.
Both independent source reviews and the 15 synthetic tests passed. Tests used
temporary synthetic files/fake executables and a mocked process-lock record;
they ran no Lean/C compiler and took no shared proof lock.

Each command must run as the direct child of the reviewed `linux_job.py` in a
root-granted exclusive slot. The worker checks the parent's exact runner hash,
actual ownership of the shared lock, canonical resource arguments, bound input
files, and declared receipt/inventory outputs. The plan proposes 12 GiB/8 hours
for con-leche and 16 GiB/12 hours for con-agua, with the established 7 GiB
reserve and one Lean/Lake worker. These are supervised starting limits, not
measured complete-replay requirements. The plan records the upstream memory
measurements supporting the con-agua proposal. Inspect actual headroom and
disk before scheduling; selected-distribution verification can repopulate about
3 GiB of read cache. No speculative reclaim or address-space ceiling is used.

Do not source a tool activation script before this worker: it rejects ambient
Lean/Lake/compiler/workflow overrides and creates its own minimal environment.
It leaves `LEAN_CC` unset because pinned Lake documents that overriding it can
break leanc. Complete selected-distribution hashes bind the bundled compiler
and libraries. `CLANG_NO_DEFAULT_CONFIG=1` suppresses direct compiler config
loading, as verified from both exact LLVM source commits; the per-attempt `cc`
wrapper additionally passes `--no-default-config` and the pinned header path.

Before either build, all tracked project sources, extra source files, commit,
origin, toolchain, package manifest and complete selected tool distribution are
checked. Con-agua additionally binds all Kraken sources and its empty package
manifest. Existing main/dependency build directories and cache maps are
refused. Excluded work/cache directories cannot redirect through symlinks.
The one Python bytecode cache created during source-only fixture staging was
preserved separately and removed from the build source tree; no tracked
source changed.

The worker builds the exact declared default targets, then probes the same
targets with `--no-build --rehash`. It requires 10 explicit con-leche module
roots plus the executable, and 1,721 explicitly selected con-agua modules.
It hashes every produced artifact, checks nonempty expected `.olean`,
`.ilean`, `.trace` and C outputs, and requires module-system files indicated
by actual fresh traces. Authentic trace schema and absence of restored traces
are checked. Source contents/metadata, package sets, tool distributions and the
phase compiler wrapper are checked again afterward. Build/freshness logs are
receipt-bound. Warnings remain visible for review; reported admitted
declarations reject success. Kernel/port correspondence acceptance remains
separate and `full_port_complete` remains false.

Failures preserve partial build directories and receipts. A resource stop can
leave the worker receipt at `building` and a log incomplete: the outer runner's
failure receipt is authoritative. After cleanup, preserve and hash the whole
attempt directory before any reviewed retry. This worker does not delete
outputs or silently reuse a failed build as a fresh attempt.
