# Ordered worker calls and block counts

The [nine-target plan](delta.json) selects 5,982 modules and 76,741
imports. The [receipt forecast](forecast.json) found 5,836 reusable
compiles, with 146 more needed if every dependency succeeds. Of those,
107 occur in more than one target. This selection includes the
[buffer growth path](../x64-main-read-growth-v1/README.md). It is separate
from the 5,535-module recursive audit already in progress.

Six drafts follow each decoded worker from reset to the first inference,
normalization, optional theorem guards, second inference and equality.
The [operand inspection](inspect_worker.log) checks the generated call
order. The proposed acceptance theorem requires a prepared report, short
input, a successful installation and workspace agreement. It still
requires the graph extension and the correspondence of reachable
calls in `AguaLPendingOrderedWalk.Remaining`.

Twelve drafts separate the successful check_block result from the raw
split count. The [static checks](inspect_blocks.log) compare the
generated preparation and pop code and inspect the declarations.
Four agreements on array 200 remain in `AguaLPendingBlockFinal.Layout`.

* The former count persists across shape construction.
* The traversed constructor groups match the later widths and end together.
* The recursor count survives the target guard and intervening preparation.
* The major count survives the class checks and cache flush.

The [writer census](inspect_writers.log) identifies 40 direct workspace
writers reachable from check_block. It also lists changes to the control
word and stores with computed destinations. It establishes no frame rule.

To reproduce the static checks with the generated sources from the
Linux rebuild, run these commands here.

```sh
python3 -B inspect_worker.py
python3 -B inspect_blocks.py
python3 -B inspect_writers.py
```

The 18 new drafts await compilation and recursive checking.
`full_port_complete=false`.
