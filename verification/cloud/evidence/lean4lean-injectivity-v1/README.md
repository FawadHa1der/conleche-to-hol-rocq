# Standalone LeanPort injectivity audit

[Source commit](https://github.com/FawadHa1der/conleche-to-hol-rocq/tree/58e9bdfdc45bdb88ddaf3028e781af6f80b000c4/verification/cloud/lean4lean/dependent) · [Theorems](../../lean4lean/dependent/Injectivity.v) · [Replay procedure](../../lean4lean/dependent/core/README.md) · [Manifest](../../lean4lean/dependent/core/pins.json)

On 2026-12-18 a fresh build copied 19 LeanPort files and 74 local proof
files into two disjoint logical namespaces. Every LeanPort file matched
its Git blob at [5aaf5789](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/tree/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq).
The driver pinned the toolchain and command supervisor and checked the
input and output hashes between commands. The only project load paths were
`-Q LeanPort LeanPort -Q Joint Joint`.

* Dependency sorting and 93 separate compilations passed. The 262 named
  assumption queries all returned `Closed under the global context`.
* Recursive `coqchk -o` checked all 93 libraries and every named query
  target. It reported a predicative Set, rewrite rules disabled, zero
  axioms and no assumed positivity, unsafe recursion or type-in-type.
  Nine warnings from LeanPort concerned import spelling and large naturals.
* The recorded command interval was 136 seconds with 1,271 samples.
  Peak sampled process-tree RSS was about 598 MiB. Earlier development
  attempts are excluded. In particular, one previous recursive check
  passed but a post-check expected a constant log row for an inductive
  type. The replay here queries its generated induction principle instead.

Run `python3 -B verification/cloud/evidence/lean4lean-injectivity-v1/review.py`
from the repository root to validate the archive offline. The [reviewer](review.py)
checks the source and receipt chains, policy, logs, memory samples and exact
set of compiled and checked modules. It does not run a kernel or establish
source provenance independently.

[Command archive](commands.tar.gz) · [Archive digests](archives.sha256) ·
[Result index](result.json) · [Build log](fresh-4.log) · [Review output](review.log)

The result applies to the pinned Rocq judgments, including unrestricted
open judgments in `venv_empty` and preservation under `VEnvPureWF`.
The original Lean files are unchanged. This audit is independent of the
con-leche and con-agua release gates. Both release status flags remain false.
