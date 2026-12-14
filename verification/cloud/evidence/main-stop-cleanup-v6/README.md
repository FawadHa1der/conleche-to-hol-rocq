# Worker shutdown through retained read interference

The [sixth build](build.tar.gz) authenticated 1,725 compiler results and
[compiled SourceSchedulerQueueActorHeldReadInterference](new-compiler-outputs.tar.gz).
Both retained phases now pass the refresh proof. All seven receipts and
their evidence files matched their recorded hashes.

SourceParallelRefinedQueueCountInvariant stopped at line 122 after 68.74 s
with a peak sampled group RSS of 7,490,662,400 bytes. The busy observer
predicate still contains the runtime projection of a constructed read state.
Reduce that projection before rewriting the returned queue local. Twelve
of 1,738 modules remained uncompiled and there was no kernel run.

The two before-review JSON files preserve the unused plan prior to the
state argument changes. The six cache records describe read-only file
advice on inactive files. The Linux runner measured actual headroom.
