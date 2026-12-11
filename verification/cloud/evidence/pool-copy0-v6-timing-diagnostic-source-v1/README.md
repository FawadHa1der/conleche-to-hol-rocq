# PoolCopy0 timing diagnostic proposal

No diagnostic has run. Full failed-generation preservation, readback, independent
review and root disposition must precede any copy or compiler command.

Use existing linux_job.py in a fresh diagnostic directory populated only from
the authenticated preserved generation. Copy unchanged source51671305 and its
586 transitive .vo dependencies; omit target outputs. Pin the copied context in
the diagnostic input manifest. These objects are never reusable proof origins.

The only compiler delta is:
coqc -q -time -R . ConLeche AguaLArenaPoolCopy0.v

Keep the shared lock, 300-second wall cap, 4-GiB RSS cap, 7-GiB reserve and
0.1-second sampling. Exact argv/environment are in proposal.json; preservation
and copied-input hashes deliberately remain unresolved.

Inventory-authenticated installed Rocq9.2 source supports -time. It emits command
byte ranges to the per-notice-flushed command.log stream. The last completed
range identifies the next candidate sentence if it is interrupted; it does not
show that the interrupted command completed. Distinguish change28-36, Qed65/91,
and Print Assumptions94/95. Only after observing timing should a separately
reviewed diagnostic copy use finer tactic splits or Ltac profiling.

Canonical source and production driver stay unchanged. This source-only packet
grants no execution or proof acceptance. full_port_complete=false.
