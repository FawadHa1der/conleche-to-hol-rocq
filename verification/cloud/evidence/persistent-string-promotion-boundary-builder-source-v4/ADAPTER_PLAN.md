# V4 adapter design pending frozen V9 source pins

This additive packet leaves V3 and all historical evidence untouched. It is
source-only preparation and has not imported or called prepare/materialize,
read actual boundary bytes, observed an alias, or issued a gate.

The V4 RetainedSnapshot has its own initially empty lexical files dictionary.
It never aliases or copies Memory.files. Explicit read/file/json authenticate
supplied canonical bytes and record the requested lexical path. The one exact
legacy Python alias records only that alias, never silently adding a canonical
snapshot observation. Canonical and alias bind do not record file reads.
Memory's canonical pins, buffers, inputs and class remain unchanged.

The lines adapter authenticates its retained full buffer before yielding, but
records a completed lexical file observation only on normal iterator exhaustion.
Partial iteration, close or UTF-8 failure cannot manufacture that observation.
No physical stream, path, ancestor, FD or Snapshot.finish observation is claimed.

The eventual materializer must explicitly call snapshot.file(PYTHON,PYTHON_SHA)
before modeled module imports, preserve all old V6/V8 preparation predicates,
and call the exact pinned V9 shared closure after full legacy predecessor checks
and before Inputs/bundle checks. No hand-copied replacement predicate is allowed.
The actual V9 helper and source pins remain pending; final source generation
must wait for those exact controls.

prepare keeps its seven-value return API and existing14-field result protocol.
Its Memory object carries the exact live Snapshot, an object/dictionary identity
anchor and completed observation copy privately. materialize must retrieve and
check that exact prepared view, call the shared closure and unchanged full
recovery.validate with it, and reject replacement or observation omission.
Constructor auto-seeding and fresh-empty fallback are forbidden.

The17-field v8-tagged binding protocol and V7 history/gate protocols remain
unchanged. The exclusive output/history/gate generation will use bindings-v9.
This prevents reuse of the occupied v8 generation without rewriting it.

Planned true-buffer tests cover the old lexical-key closure refusal, exact new
helper acceptance, explicit canonical observation, missing/omitted/replaced
views, incorrect canonical pin/hash/resolution, unknown aliases, all accessors,
independent snapshots, Memory/Inputs canonical-only domains and exact old
predecessor predicate conservation. Physical and authority flags remain false.
