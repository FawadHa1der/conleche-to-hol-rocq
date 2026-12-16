# Return to the ROM reader and derive the ordered worker effects

The [selection](selection.log) retains all 3,826 entries from the
[preceding push and worker plan](../x64-nanon-return-v1/README.md).
Its three roots cover 3,836 modules and 48,121 imports. There are
3,688 source matches with the [joint audit](../agua-rows-audit-v1/README.md)
and 72 more with the [anonymous reader](../x64-anonymous-v1/README.md).
The remaining 76 include 63 new modules. Use both compiler origins.
This comparison of source plans gives no compiler or kernel credit.

* `X64DriverAnonymousReturn` adds the six-instruction epilogue
  following the first successful non-growing push. The goal is
  88 numeric instructions back to `rom_name + 79`, including
  the caller's return address, saved stack and result relation.
  Code and placement assumptions, earlier block decoder steps
  and later reader execution remain open.
* `AguaLPendingOrderedEffects` obtains worker operands from the
  live literal rows, including reuse of an existing slice by modulus
  and gcd. The local effects still require the actual interner children
  and positive memo miss cases. Simulation of the calls themselves
  is a further obligation.
* `AguaLPendingAndConflicts` retains the [installation and canonical
  comparison cases](../agua-worker-nanon-v1/README.md).

The [seven tests](plan-tests.log) and round trip of the [delta](delta.json)
passed. To expand the inputs from the repository root use

```sh
p=verification/cloud/evidence
d="$p/agua-ordered-effects-v1"
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  "$p/agua-elf-request-rows-v1/plan.json" "$d/inputs" "$d/delta.json" \
  --via "$p/agua-output-report-v1/delta.json"
```

The new drafts await compilation and recursive checking.
`full_port_complete=false`.

The driver exited 1 with 39 new successes, 3,760 reused modules, five
source errors and 32 blocked modules. The errors concern opacity of
`bound`, arity of `publish`, two equations reduced by case analysis
and a tactic after the address equality had already closed. The
8,024-file archive compared exactly. The origin check verified all
3,799 successes. This is a failed diagnostic with no audit credit.
