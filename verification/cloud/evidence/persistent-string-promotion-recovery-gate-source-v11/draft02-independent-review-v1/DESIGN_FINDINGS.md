# V11 successor design review

This is preliminary source review while draft02 is mutable. It grants no final
source clearance, runtime authority, proof acceptance or full-port completion.

1. `v11_static_provenance` originally called `reader.file` unconditionally.
   The guard's `V7BoundInputs` provides `bind`, `json` and `map`, but no `file`.
   The successor must preserve V10's explicit file-or-bind interface handling,
   with `retain=False` for the bound case. Current canonical Pool checks must
   use the unwrapped reader. Test both a snapshot-like reader and a bound-only
   reader; do not grant an implicit fallback for unsupported interfaces.

2. The new generation5 archive route must require all four observed controls
   for session64642:109912,109914,109915,109916. Generic control derivation sees
   only launcher109916 and the same receipt parent. Without an explicit join,
   a candidate history could omit the other three ancestors and shrink its
   declared union. Derive the exact controls from pinned raw ancestry and join
   them to root actual metadata; exclude the explicitly shared ancestor599.

3. The new stopped-proof route needs the analogous exact five controls for
   session73700:105111,105113,105114,105115,105205. Generic derivation observes
   launcher105115 and receipt parent105205, leaving the other three ancestors
   unconstrained. Bind the retained raw ancestry and metadata history; reject
   missing controls and altered process identities. Old V10 jobs stay unchanged.

The actual retained history with467 leaders and42 controls is not disputed.
These findings concern rejecting incomplete or altered future history inputs.
The author has been notified; final review must inspect the frozen corrections
and their negative cases. No actual reader preparation, process scan, compiler,
archive operation or proof worker was executed by this design review.

`full_port_complete=false`.
