# Worker initialization and wait-resume diagnostics

The [seventh build](build.tar.gz) authenticated 1,726 existing compiles.
All six command receipts and their evidence hashes matched. The projection
reduction in the busy-observer proof passed. The queue-count file stopped
at line 510 after 84.78 s. In the TakeReply branch the existing variable
answer conflicts with the name given to the queue reply inside try solve.
The fallback tries to prove a returned/free conjunction using an active
caller protocol. The updated source gives the queue reply its own name.

The [development session](diagnostics.tar.gz) used the same 12 GiB RSS
cap and 7 GiB reserve as a Main compile. The first queue-count trial loaded
and printed five closed contexts. Trial 01 exposed an unresolved state
projection in resume. Trial 07 passed the state explicitly and loaded.
Trial 05 exposed a queue actor rewrite in the generalized main predicate,
where both the constructed state and the packet alias matter.

For these diagnostics coqtop loaded files into one session. References to
earlier trial modules were local, so their Require entries were omitted
from subsequent copies. Some trials omitted Print Assumptions. The files
queued during the session are archived, including any unprocessed inputs.
The run stopped after 183.89 s at the sampled RSS limit during trial 09.
No completion of that trial or of the queued recurrent-stop input is claimed.
The shared session produced no certified objects. Ordinary compilation of
each source and recursive checking of the full closure are still required.
