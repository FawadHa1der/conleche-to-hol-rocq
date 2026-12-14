# First anonymous name on the presized heap

The six [listed sources](sources.sha256) compiled in bounded Linux
diagnostics. The [archive](diagnostics.tar.gz) preserves the driver,
trial sources, logs and receipts for six successes and five failures,
excluding object files and symbol indices. One failure concerned the
fuel induction. Four were in the reduction of the miss and closed-scratch
branches. All command evidence and generated object hashes were checked,
as were the six successful input source hashes.

The general transfer lemma requires lookup equality and closure under
every syntactic call in the selected functions. It proves equality of
the two interpreters on that set at every fuel, including failures.
The generated original and inlined programs meet the condition for
intern_nanon, nanon_find and nanon_push. The existing conditional
nullary-store theorem therefore also applies to the inlined interner.

Separately, the concrete first call executes on the presized heap. At
depth k + 2 it probes slot 7, reads a zero at array 34 word 16 and
observes closed scratch storage. The two subcalls each get k + 1.
The four checked writes are as follows.

| Array | Word index | Value |
| ---: | ---: | ---: |
| 33 | 0 | 0 |
| 34 | 16 | 1 |
| 34 | 17 | 0 |
| 1 | 34 | 1 |

Both generated programs return the handle 0 on this heap. The inserted
record agrees with appendRecord for CAnon. The reader resumes at
cursor 2 with the updated heap. Neither a successful interner execution
nor well-formedness of the nullary store is assumed by this concrete
result. It still needs a recursive kernel check. The full parent
reader, x64 interner and checker are separate obligations.
`full_port_complete=false`.
