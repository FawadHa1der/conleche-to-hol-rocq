# Combined replay passed the memo wrappers and reached row 104

The replay executed all four memo proofs including both FROM_BODY
statements in row 89. It passed through Source_bulk_instantiation
(row 103) and stopped with unsolved goals during
Source_bulk_inference_frames. The terminal command exited 2 after
525.57 seconds. The [driver](terminal-tool-return.json) exited 1.
No new source registrations are accepted.

The [independent review](failed-review.json) checked all 26 command
receipts, prior inputs, staged and linked files, evidence hashes,
the failure and the 31,626-row audit prefix. With the checkout at
cc5676539 and the recorded Linux builds in place, verify the archive
sidecar from the repository root and run from this directory

```sh
python3 -B review_failed.py | cmp - failed-review.json
```

[Isolated tests](../hol-chained-frames-trials-v1/README.md) cover
the next proof change. The accepted prefix remains 405.
`full_port_complete=false`.
