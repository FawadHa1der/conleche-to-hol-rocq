# Uninvoked raw-stderr plumbing source

This additive milestone implements only transport framing and an uninvoked
sink. It does not complete the theorem emitter. The frozen alias frame,
seven-binding reader, canonical codec and structural codec are concatenated
unchanged before the new fragment; the assembled source still has exactly
eleven imports. No older draft or M2 consumer packet is edited.

`emitSuppliedRecords` reads the effective `Lean.Core.stderrAsMessages` option
and fails if it is true, before reading bindings, invoking the pure supplier,
obtaining the current stderr stream or writing. It then reads exactly the
existing seven bindings, obtains supplied semantic records through a **pure**
callback, frames the header/footer and pre-encodes every canonical UTF8 row
with one LF. It obtains `IO.getStderr`, calls that `FS.Stream.write` directly
for each row, and flushes after the final footer. The fragment neither changes
options nor replaces streams, opens files, launches processes or writes stdout.
It does not close stderr: flush is not EOF or terminal collection.

The header owns the distinct M2 raw schema, channel, observed inner option,
four external identity/nonce bindings, fixed universe policy and the existing
two authority rows. Supplied raw module/root Names use the existing structural
codec; supplied counts use decimal strings. Those supplied values are not
claimed to have been observed. The footer constructor contributes only schema
and kind and rejects duplicate keys, including collisions with those keys.
All remaining footer fields are supplied. It has no `sourceAuditComplete`
producer and does not synthesize root success, empty errors or closed gates.
Middle records are supplied verbatim as Json values. The canonical codec
rejects numeric Json values. M2 remains the separate full consistency checker;
this layer does not duplicate or weaken its semantic requirements.

The pure supplier is deliberately absent, and there is no top-level invocation.
It must eventually construct all actual checked ConstantInfo records, module
origins, root kernel judgments, raw/alpha/alias comparisons, recursor-aware
dependency and axiom calculations, compiled views, obligations, counts and
completion fields. Their enumeration/provider boundaries and every one of the
ten compiled-trust gates remain open. Passing synthetic framing cases does not
satisfy these obligations. A complete report must pass M2 with the original
actual empty stdout, complete raw stderr, authenticated ACK/collection and
original complete terminal evidence. M2 itself remains pending independent
review at this milestone's construction.

The externally supplied `runContractSha256` must identify a concrete,
independently authenticated **noncircular document**. A future supplier must
freeze its identity domain and byte encoding explicitly, for example an
outer immutable envelope that binds a payload with no self-digest field.
It must not simply choose a digest value and insert it into a document's
own hash field. This plumbing echoes the seven existing bindings and does
not implement that supplier or authenticate any contract, provider, source,
emitter, compiled-obligation manifest or environment policy.

The inner effective false observation does not prove that either outer
isolation wrapper used false, or that the current thread's stderr equals the
collector's OS stream. CLI/build-time/setup precedence, initializer effects,
the compiled stream/UTF8/canonical/SHA providers, actual compilation and
known-answer checks, and external supplier authentication remain unresolved.
Pre-encoding retains the whole report in memory; no measured resource budget
is claimed. An IO error may leave a partial raw stream that must be retained
and rejected; this source never converts failure into successful collection.

All tests are source checks and Python transcriptions with synthetic inputs.
No Lean executable, original proof artifact, current environment value,
archive, process, lock or provider is accessed. The packet grants no execution
authorization, and every proof/runtime/resource acceptance flag and
`full_port_complete` remains false.
