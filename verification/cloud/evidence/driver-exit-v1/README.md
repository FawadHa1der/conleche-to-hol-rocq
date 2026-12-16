# Linux driver exit observation

The [monitor](../../driver_exit.py) and its [nine tests](tests.log)
cover future launches of the two Linux proof drivers. Run the isolated tests
from the repository root using the same Python interpreter as the driver.

```sh
python3 -B -m unittest discover -s verification/cloud -p test_driver_exit.py -v
```

For a new long launch let `argv` be the exact original command list,
including the absolute interpreter, `-B`, `-u`, relative driver filename and
all arguments. From the repository root use this shell command string for
`exec_command`.

```python
cmd = 'exec ' + shlex.join(argv[:3] + ['verification/cloud/driver_exit.py'] + argv[3:])
```

Do not add shell redirects. The monitor exclusively creates
`verification/cloud/evidence/<build-name>/driver.log` and publishes a
`driver-start.json` after the spawn. Retain the ordinary
`launch-tool-return.json` as soon as the supervisor gets it. Publish
`terminal-tool-return.json` only on an actual terminal response from
the tool. A tool response describes the monitor process.

Run `driver_exit.verify(argv)` from the repository root with the original
expected driver command. Use the original interpreter, monitor, and driver
revision. This checks the real tool launch, independent start and exit
observations, exact commands and hashes of the log and driver result.
If a quick command ends before its tool launch record is available, Linux
status is recorded with a null launch-tool digest. Verification deliberately
fails closed in that circumstance.

The monitor retains Linux `waitpid` status only if it survives to observe
the driver exit. A signaled child has a null exit code, the signal number
and raw status. The monitor itself returns 128 plus the signal number.
Require a normal zero driver exit, a present result, the usual proof
receipts and independent kernel or HOL audit, and check any available
terminal return against the corresponding launch. The verifier rejects
mismatches in the tool session or monitor exit code. A standalone monitor
record provides no proof credit. Never infer a terminal tool result from
the monitor. Check surviving jobs before repeating interrupted attempts.

`full_port_complete=false`.
