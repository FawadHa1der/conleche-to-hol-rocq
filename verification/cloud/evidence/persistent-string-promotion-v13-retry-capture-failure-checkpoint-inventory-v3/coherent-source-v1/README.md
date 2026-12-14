# Coherent source checkpoint inventory

The finite checkpoint selects 90 files totaling 2,760,288 bytes: the sealed898
author packet (17), its peer packet (17), the sealed893 author packet (15), its
peer packet (18), and the phase analysis (23). Selection comes only from their
sealed allowlists. Peer manifests and freezes and their explicit trailing seal
returns are added to each peer's own finite list. No referenced external file
becomes selected merely because a metadata map mentions it.

All 285 prior pin claims match over 85 selected files. The five trailing seal
tool returns are newly observed pins, accurately distinguished from prior
manifest authentication. Failed drafts, unsuccessful tool returns, earlier
reviews and their later qualifications remain selected unchanged. Historical
source-only statements are retained as historical statements despite the
parent's subsequent canonical placement.

The independent review uses a narrower set of pin-authority occurrences (183)
than the author's 285; both independently identify the same 85 prior-pinned
files and five new trailing controls, and match every selected hash and size.

Use `selected-source-files-allowlist-v1.txt` for these 90 files. The inventory's
own evidence has a separate finite allowlist. Canonical runtime targets, root
placement records and directory, documentation changes, active concrete source
peer work and boundary authority audit work are excluded and remain parent-owned.
The selected bytes were all untracked when observed; no staging is performed.

This packet inventories source and metadata only. It does not rerun source
tests, import operational code, read or stat payloads, or start proof, capture,
archive or provider jobs. It does not validate complete runtime authority,
admit any phase, or change full-port completion from false.
