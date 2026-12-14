# Frozen G7 anchor-key repair source inventory

The selected checkpoint has 40 files totaling 466,763 bytes: the parent's repair
source packet (12 files), the additive union of the independent original and
final repair reviews (16), the subsequently frozen follow-on plan (5), and its
independent dependency note (7). Selection comes from finite frozen allowlists,
without recursive dependency expansion or Git staging.

The original inventory-v1 and its actual tool return remain unchanged. They
recorded 28 repair source/review files before the plan was admitted to this
inventory's scope. Inventory-v2 adds the 12 newly frozen files and rechecks all
28 original bytes. It confirms 86 prior pin claims over 36 files. Four trailing
seal returns are newly observed pins, explicitly distinguished from previously
authenticated files. Failed01 and the author's first failed tool return remain
selected, as do the independent original and final manifests and freezes.

The independent v1 review used five explicit anchors and therefore counted 67
claims; the author v1 used six (also anchoring the original independent freeze)
and counted 68. Both selected exactly the same 28 files and byte total. This is
an authority-count difference, not a byte or membership discrepancy.
The final reviews similarly count 86 versus 84 claims: the author also supplies
an explicit dependency-note anchor. The peer confirms both extra anchor hashes
through descriptors and independently matches all 40 file hashes and lengths.

Use `selected-source-files-allowlist-v2.txt` for the final selected source set.
The inventory's own evidence has a separate finite allowlist. Root source
clearance records, actual capture/failure evidence, external dependency payloads,
and any future regenerated production files are outside this inventory. Source
semantics and runtime admission are not revalidated here. No selected source is
imported or executed; no proof, capture, provider, or archive job is started.
Proof acceptance and full-port completion remain false.
