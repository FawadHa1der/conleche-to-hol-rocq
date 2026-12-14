# Retry capture failure source checkpoint inventory

This packet inventories exactly 133 source and review files (918,231 bytes) for
the checkpoint after the failed retry capture. It grants no runtime admission,
proof acceptance, or full-port completion. It does not validate the actual failed
capture. The root owns the separate actual L11/A11 preservation inventory.

Selection is finite: issuer author (43), issuer peer (26), success-verifier source
(25), verifier retarget plan (18), final initial-stage phase ledger (12), issuer
root reviews and producer/return (5), and phase root reviews and producer/return
(4). The existing packet allowlists preserve unsuccessful drafts, findings, and
tool returns. The issuer author's three trailing sealing controls are added
explicitly. Referenced external source and payload dependencies are not expanded.

The inventory confirms 306 existing pin claims over 124 selected files. Nine
files have newly observed pins: the two root producer scripts, their two tool
returns, and five trailing packet seal returns. Their distinct pin status is
recorded per file; no preceding manifest authentication is invented. Every one
of the 133 selected files was untracked, with no ignored or extra untracked file
inside the selected scopes at the recorded observation. The independent phase
inventory also confirms that its 38 earlier packet files are tracked unchanged.

The source allowlist is `selected-source-files-allowlist-v1.txt`. The packet's
own inventory evidence will have a separate allowlist; neither includes actual
capture evidence or active repair, failure-validator, or adapter work. The
inventory records other untracked path names only, without opening or measuring
their contents. That list is a point-in-time observation, not a claim that new
parallel work cannot appear later. Two unrelated untracked files in the older
initial-capture-stage-source-v1 directory are excluded because neither the
selected manifests nor the new phase root map selects them.

`inventory.py` reads only these selected metadata/source files, uses read-only
Git listing commands, and exclusively creates its two output files. It neither
imports nor executes selected sources, reads actual payloads, stages files, nor
starts capture, archive, scan, provider, or proof jobs. Historical source-only
flags in selected packets retain their original meaning and are not rewritten
after the subsequent failed capture.
