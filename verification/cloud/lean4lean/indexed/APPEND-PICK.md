# Adding forwarding declarations to a mixed LeanPort environment

Start with a table of declarations already in use. Some are named
forwarders on an arbitrary common arrow tree painted with bottom
at the leaves. Others can be unrelated. Which new forwarding
requests can the checker accept, and which old observations survive?

[AppendPickBatch.public](AppendPickBatch.v) recognizes **raw requests**
against that table. Its inputs are the fuel, the old selected names
in chronological order, the domain tree, the actual environment and
the requests. No old graph, new graph or numerical offsets are
supplied. For every output table, success is equivalent to membership
in the stated grammar **and** LeanPort's
`check_declarations f env rs = Accept out`.

## The three different judgments

1. **Reading a slice.** [PickRead](PickRead.v) looks up each
   selected name at its first visible binding. A forwarding body
   wraps the bound variable in a word of unary calls to earlier
   positions. The dictionary is chronological. The internal graph
   is newest first. [AppendPickCore.initial](AppendPickCore.v)
   shows when extending the dictionary keeps the old graph valid.
2. **Public admission.** For a readable old slice, assume a dictionary
   of the right combined length and in-range body positions.
   [AppendPickAdmit.public](AppendPickAdmit.v) gives necessary and
   sufficient conditions. The combined names must be distinct.
   Each new name must be absent from the **whole** existing table
   and outside LeanPort's reserved names. Every call must refer
   strictly backwards. Fuel must reach `ComposeAdmit.limit a more`,
   the maximum for the new requests alone. The output is the exact
   installation. [AppendPickInfer.checking](AppendPickInfer.v)
   distinguishes timeout below fuel two from a missing reference
   at fuel two or above when checking a generated body at its prefix.
   These results require no certificate for unrelated old rows.
3. **Certification.** With a chunked old table and the same slice
   and position conditions, [AppendPickCert.cert](AppendPickCert.v)
   characterizes certifiability of the installation. It requires
   old certifiability, combined distinctness, freshness and backward
   calls. The primitive-name filter and public fuel do not appear in
   this declarative equivalence.

[AppendPickEnd.raw](AppendPickEnd.v) ties the results together.
Every old successful lookup, including unselected ones, returns
the very same declaration after success. A certified, chunked prefix
gives a certificate for the extension. For an in-range word applied
to a local argument that passes the public call check, the theorem
then supplies [PickTyped.behavior](PickTyped.v), including the
weak-head round criterion in both modes, declarative equality,
labelled reduction and the rechecking and conversion thresholds
for the residual.

This extends the [empty-start result](PICK.md). It does not remove
the hypotheses on a typed call, prove certification from successful
lookup alone or justify hostile recursors. The [arbitrary-tree
typing theorem](../arrows/Universal.v) remains conditional.

## A hidden collision

For **every** name and domain, install a hypothetical second copy
of an existing identity. Selecting the name still gives the same
graph. [AppendPickEnd.collision](AppendPickEnd.v) proves the original
table certifiable and the overlay uncertifiable. No public fuel
accepts the duplicate. Checking freshness only among selected old
names would miss this conflict.

## Inferring the old names

[The projected experiment](prefix-closure.mjs) asks whether any
selection of prior names works when only the dependencies are known.
Follow first-visible references from new bodies, reject pending
cycles and forward references, and emit old names on return from
the traversal. An unrelated cyclic component outside the reachable
set need never be inspected. On **139,944** finite cases, the result
agreed with **2,239,104** ordered-subset tests. In all 17,163 successes
the chosen set was contained in every successful selection. In
1,658 cases several orders of that minimum set worked.

These numbers concern same-domain word graphs with a distinguished
unrecognized row, one representative reserved name and sufficient
fuel. They do not certify the JavaScript or quantify over LeanPort
environments. The next proof should establish an inclusion-minimal
reachable *set*, allowing different valid orders. A successful public
check can still fall outside the grammar, for example when a called
old name is an assumption.

## Direct LeanPort controls

[The case generator](append-cases.mjs) imports LeanPort directly in
its output. Among the 78 concrete cases, replace the old identity
at name 7 by a same-typed assumption. Append 41 calling 7 and 3
calling 41 twice. Both versions install the same requests and type
check the call on variable x. The identity gives x, while the
assumption leaves `7 (41 x)`. A first prediction of `7 (7 x)`
failed because weak-head evaluation stops at the neutral head.
The inner argument remains unevaluated.

The generated tests also vary forward and unknown names, duplicates,
timeout and shadowing. The cyclic prefix and stale hidden bindings
are constructed raw inputs. Their public reachability is not
assumed. See [the replay guide](REPLAY.md) for the separate checks
of these examples and the general theorems.
