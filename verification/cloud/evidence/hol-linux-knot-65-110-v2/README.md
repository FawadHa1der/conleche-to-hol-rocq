# Interrupted HOL arithmetic and promise prerequisite run

The [archive](build.tar.gz) contains the staged input plan, sources, compiled
objects and all command evidence through the interruption. Its SHA-256 was
checked and its contents were compared to the original directory.

The prior [47-source attempt](../hol-linux-knot-65-111-v1/README.md) failed
at compilation. This attempt selected rows 65–110 and used the
[arithmetic corrections](../../HOL_KNOT_ARITHMETIC.md) from commit
`85b04486`. Row 111 also needs finite-set operations. The selector recorded
288 exports, 102 declarations, four types and eight type witnesses.

Commands 1–52 have successful execution receipts, including compilation of
all 46 sources, linking and OCaml registry inspection. The Cloud connection
dropped during command 53. On reconnect no proof process was running. The
last attempt directory, `20261214T181736-5b0025a6dcb3494e80b979fd466a6b2b`,
has its request, admission, samples and partial log. No final receipt,
replay result or audit survived. There is no final tool return to archive.

This is an interrupted attempt. No new proof or correspondence is accepted.
The last accepted mathematical prefix remains 405. Keep the directory
intact and use a new build directory for the retry.
