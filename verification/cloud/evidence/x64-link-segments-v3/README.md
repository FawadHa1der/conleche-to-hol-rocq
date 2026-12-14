# Linked image, relocation and numeric execution trials

The [archive](diagnostics.tar.gz) preserves all 26 compiler trials.
The [review](trial-review.json) checked receipt evidence and output
digests and the source hash of each attempt. All 20 selected modules
eventually compiled with the current source. Two earlier compiles of
X64LinkSegments are superseded. Two errors and two 45-second resource
stops remain failures. These trials give no recursive kernel credit.

## Linking cost

Both [earlier attempts](../x64-link-segments-v2/README.md) spent most of
their time converting equivalent parsed lists. X64LinkSegments now
proves equality from a decidable comparison of complete directives.
The [generator](../../checker_link_segments.py) keeps the existing
validBlock theorem in its original form and evaluates the comparison
with the VM. No equality is assumed. Refinement, computation and proof
closing for chunk 0450 took 0.004, 0.724 and 0.173 seconds. The final
group took 4.33 seconds in total. Group 000 took 3.99 seconds.

The [manifest](manifest.json) identifies the new 47 files. The
[finite tests](tests.log) verify ordering, entry address, spans and
bad inputs. Reproduce with the grouped inputs documented in the
[first generation](../x64-link-segments-v1/README.md).

```sh
python3 -B verification/cloud/checker_link_segments.py --output /workspace/.proof-native/checker-link-segments-v3
python3 -B verification/cloud/test_checker_link_segments.py -v
```

## Proof boundaries

- X64TargetRefs now unfolds refOK before splitting the lookup. The
  segment proofs connect local destinations to the global label index.
  Only groups 000 and 045 ran in this diagnostic.
- X64RebaseImage moves the verified rows to an arbitrary bias satisfying
  the relocated interval bounds. Relative branches use the actual
  displacement and a resolved label.
- X64NumericExecution derives a state-only step using the current memory
  and numerical targets. X64ExecutionBound gives a finite executable
  path for every stream of undefined choices, with a uniform bound
  for a given terminating execution judgment.
- X64ELFCall explicitly selects the mapped ABI state. The first attempt
  let unification pick the old state. The loader model parses the pinned
  [metadata](../x64-elf-metadata-v1/README.md), applies arbitrary
  relocation values to the declared slots and proves that the mapped
  text and separated ABI footprints are preserved. X64ELFContent proves
  all four slice constraints can hold simultaneously, leaving other
  file bytes arbitrary.
- X64DriverNanonMiss separately connects the physical first lookup
  to the 42-step empty probe and the source reply. It is additional
  trace coverage and needs its own recursive check.

The complete global index, integrated driver and runtime, system loader,
hardware correspondence and final cross-system audits remain open.
`full_port_complete=false`.
