# The new group compiles and reaches the weak head normal form loop

All 22 compile, link and inspection commands passed. The process replayed
the predecessor, reached HSET_END and ran the modules for rows 111–113.
The [replay](driver.log) stopped in the initializer of row 114,
Source_cached_whnf_loop, with a Failure from ISPECL.

The [independent failure check](diagnosis.json) verified all 23 commands,
3,231 inputs and the terminal failure. The original extension runner and
[full build](build.tar.gz) are preserved. No registration report was issued.
The certified prefix remains at [row 110](../hol-linux-knot-65-110-v9/README.md).
`full_port_complete=false`.
