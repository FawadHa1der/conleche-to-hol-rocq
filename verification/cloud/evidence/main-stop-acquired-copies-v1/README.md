# Working objects from the two refused Main audits

[Attempt 2](../main-stop-acquired-v2/README.md) and
[attempt 3](../main-stop-acquired-v3/README.md) each had 1,743 compiler
objects. The supervisor hashed them before admission. Neither kernel
process started. The [original compiler build](../main-stop-acquired-v1/README.md)
and [successful retry](../main-stop-acquired-v4/README.md) still have all
objects. Every retired file matched both reference copies. Object sizes
sum to 557,892,323 bytes per attempt. The utility also checks the
committed indexes, the failed receipts and the successful audit.

The [tests](tests.log) and both dry runs preceded retirement. Both
post-checks reported zero additional changes. Keep these refused
attempts out of live origin lists until restored. For live inspection
or reuse run the corresponding command in an idle workspace.

```sh
python3 -B verification/cloud/rocq_refused_copies.py restore --main-attempt 2 --sha256 84b549f7265c7baf4432bb24557b758b813eab5daa92d180b4128d8e37c56e1c --apply
python3 -B verification/cloud/rocq_refused_copies.py restore --main-attempt 3 --sha256 9384b0cfee5e8e34c9cf63166ee226d6daefeb19e3fa455b8efe78d11c830a4a --apply
```

Neither refused attempt receives proof credit. `full_port_complete=false`.
