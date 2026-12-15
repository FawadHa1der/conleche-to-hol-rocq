# Quiet acquisition and singleton result

Source plan only. The [plan](plan.json) includes 1,747 modules, 31
targets and 20,337 project imports. The [earlier build](../main-stop-reachable-v1/README.md)
compiled the progress-report fault schedule. These three additional
sources still need coqdep, compilation and recursive checking.

* FirstGet constructs the first record read and successful take, selects
  the self installer and supplies the actual controlled Get. It starts
  with a nonempty declaration list, positive partition count and zero
  reporting stride.
* NextClaim handles a later in-bounds key given a ready prefix. It must
  preserve the other records and earlier readable slots. It stops at
  entry to the installer.
* Singleton aims to connect one such acquisition on a single declaration
  with report registration and shutdown. It compares accepted and
  rejected verdicts with the serial fold. A misprediction remains a
  separate case.

Publication and release for the general suffix, arbitrary contention,
worker interleavings and runtime identity remain open.
`full_port_complete=false`.
