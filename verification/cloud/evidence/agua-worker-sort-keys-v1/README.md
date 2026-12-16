# Sort keys at the ordered worker calls

The [15-root plan](selection.log) extends the [word and array
drafts](../agua-parent-word-v1/README.md) with 23 sources. One
[independent traversal](prefixes.py) reproduced the [plans and pins
of all five selections](independent.log), including the unchanged
3,927-module compiler origin. Expand this [delta](delta.json)
using the same base and shared delta as the word draft. The CLI
round trip and [seven tests](plan-tests.log) passed.

The three additional roots separate the remaining obligations.

* `AguaLPendingKeyOrdered.both` aims to supply the sort key input
  for every reached `intern_sort` in the two ordered worker calls.
  It retains the initial graph, table, sort and name conditions,
  the readable parameters of `lv_intern` and the memo entry invariant.
* `AguaLPendingNameHeaders.tables` derives the name condition from
  decoded occupied environment records and the existing front-end
  meaning of the level parameter names. The slot predicate is named
  `RowParameter` to distinguish it from a Rocq declaration.
* `AguaLPendingMemoSortFlow.entries` treats the actual lookup,
  insertion, resize, rehash and clear paths. It still requires an
  initial cache invariant, ordinary execution, preservation of readable
  levels and a readable value on a successful `ilpl_put`.

Use the entire 3,976-module selection for the compiler diagnostic.
All 49 new modules remain outside the 94-root recursive request.
Source selection does not establish these statements.
`full_port_complete=false`.
