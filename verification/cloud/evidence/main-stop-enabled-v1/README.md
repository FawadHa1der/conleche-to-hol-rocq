# Constructing worker shutdown schedules

This is an unexecuted [source plan](plan.json) with [pins](pins.json).
The four new files extend the [previous audit](../main-stop-cleanup-v9/README.md).
The plan contains 1,742 modules and 20,083 project imports. It awaits
coqdep, compilation and recursive checking.

* **StopOpen** schedules a worker that holds the stop cell until it puts
  the original boolean back. This takes at most two reference ticks.
* **StopRun** constructs the six main actions at SetBegin when the
  mutex has no owner. Together with StopOpen the bound is eight. The
  proof also connects the initialized worker history to the cleanup walk.
* **StopMutex** adds up to four actions for a worker ready to unlock,
  holding a positive stop reply, or finishing a count read from a retained
  reply, ResumeRead or DoneRead. The zero-count case releases by waiting.
* **StopCaller** starts with initialized claim and refined worker histories
  at RegisterDrain. It uses the drain and counter steps and the actual
  commit loop program with an empty list of acquisition calls. On a normal
  return the clock reads and report registration precede the normal stop
  site with resolveAll determined by the result. A loop exception selects
  cleanup immediately. The main steps run without intervening workers.
  The normal case needs an available report cell with a valid value.
  A shutdown schedule at the new entry still requires a free mutex.

The schedules are existential and count through notification. They do
not bound the subsequent serial promise walk. The arguments leave open
arrival at RegisterDrain, nonempty acquisition histories, other owners,
worker publication, refinement to the old stop control, general scheduling
progress and full correspondence. `full_port_complete=false`.
