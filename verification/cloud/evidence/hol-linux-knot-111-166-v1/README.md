# First attempt at rows 111 through 166

The isolated [cache diagnosis](../hol-cache-native-trials-v1/README.md)
succeeded on trial k. The [provenance check](provenance.json) ties
the three candidate sources to those supervised commands. Both j and k
are saved in diagnostic-inputs.tar.gz. The runner checks the inverse
of each proof edit and rejects changes to quoted statements.
The wildcard pass separately checks 63 whitespace insertions at
specific HOL pattern sites in 20 files. It tracks both forms of
affected quotations. Historical source files are unchanged.

The [preflight](preflight.json) checked the predecessor and prepared
56 rows with 320 exports, 154 declarations, three types and six
witnesses. OCaml compilation of the first new group stopped on row
115. The pinned core does not export option_CASES. The next attempt
uses `cases "option"` in the staged proof. The original runner is
saved here as hol_knot_extension.py.orig.

[Independent review](diagnosis.json) checked all four commands and
3,116 pinned inputs. No new prefix is certified by this run.
`full_port_complete=false`.
