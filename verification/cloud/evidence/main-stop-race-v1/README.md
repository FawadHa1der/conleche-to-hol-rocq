# Worker holds the idle lock as Main stops

The [36-target plan](plan.json) contains every module from the
[quiet-loop selection](../main-stop-quiet-loop-v1/README.md).
It adds three draft proofs. All 1,744 earlier modules have possible
compiler records from [the reachable fault build](../main-stop-reachable-v1/README.md).
Ten modules need compilation. The runner must verify the earlier
records before use.

* [StopRace](../../../../rocq/SourceParallelWorkerStopRace.v) follows
  the two stop reads and an explicit interleaving while a worker
  owns the scheduler mutex. Main fails to acquire it before unlock.
* [StopRaceCatch](../../../../rocq/SourceParallelWorkerStopRaceCatch.v)
  takes a live report to a write or flush error and follows the catch
  through worker notification and promise cleanup.
* [StopRaceTwo](../../../../rocq/SourceParallelWorkerStopRaceTwo.v)
  constructs one schedule for two workers and one declaration.
  One worker reserves the record. The other observes an exhausted
  cursor and reaches the idle lock before drain registration.

The model covers a single schedule. The first worker remains paused
at CursorSelected. The proof does not establish task joins, termination
of all workers, or equivalence to the native runtime. Compilation and
recursive kernel checking remain open. `full_port_complete=false`.
