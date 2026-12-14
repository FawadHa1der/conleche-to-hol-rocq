# Worker retry blocked at memory admission

After 1,714 verified reuses, the next compile was refused before launch.
Measured headroom was below the 12 GiB compile cap plus the 7 GiB reserve.
The attempt provides no test of the phase projection fix or the new shutdown
sources. The archive contains staged sources, driver inputs, reuse markers,
receipts and logs. It omits duplicated objects already identified by digest
in the original builds. No recursive check ran.
