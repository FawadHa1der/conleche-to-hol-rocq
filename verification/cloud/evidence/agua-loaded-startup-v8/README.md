# Eighth startup selection

The [plan](delta.json) against the [original base](../agua-elf-request-rows-v1/plan.json)
retains all 3,826 modules and 46,832 imports. Its only reuse origin is
the [seventh run](../agua-loaded-startup-v7/README.md). No previous
origin had a successful marker for any of the 33 remaining modules.

The changes address all nine failed modules. They make the natural
number length explicit in five level intern proofs, reduce the return
pointer in PinAllocate, expose the heap update in PoolLoop, select the
actual recursive call in PoolLists, and pass the full count control to
a word-level bound in SliceRows. The dependent PinProduce proof now
unfolds the opaque bound locally. The proof statements are unchanged.
The build is compile-only.

The [archive review](verify.json) and [origin check](check-origins.log)
verified 3,810 compiles, including 17 new ones. No timeout occurred.
SliceRows completed in 1.907 seconds. WorkerReturn compiled with a
closed assumptions report. The five level intern proofs, SlicePush,
SliceIntern, SliceTrace, PoolLoop and PoolLists compiled too.
Four source errors blocked twelve further modules. The
[ninth selection](../agua-loaded-startup-v9/README.md) addresses them.
