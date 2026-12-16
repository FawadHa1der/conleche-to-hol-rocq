# First non-growing anonymous-name push

The draft target `X64DriverNanonReturn` connects 14 instructions
after the lookup return with 68 in `nanon_push`. It follows the
persistent non-growing branch, four data writes and the native RET
back to the suspended interner. It requires the earlier call frame
and new image and placement hypotheses for two code regions. The
interner epilogue, the whole mapped path and actual source-to-native
correspondence are still open.

The [source comparison](compare.py) matches 363 and 22 literal bytes
to the pinned [text inspection](../x64-whole-layout-v1/README.md).
It checks the 68 step references in order and the eight branch
destinations against signed relative displacements. Repeat with
`python3 -B compare.py` here using the original text table. Compare
with [the recorded output](comparison.log). This provides no kernel
result or proof that the code is present in live memory.

The [selection](selection.log) retains the [entire previous draft](../agua-live-effects-v1/README.md).
There are 3,826 modules, 47,845 imports and 66 modules outside
the two source plans used to predict reuse. The [plan tests](plan-tests.log)
and a byte-for-byte round trip of the [delta](delta.json) passed.
Follow the earlier expansion instructions with this directory in
place of the earlier selection. The original three paths are
covered by the new three roots. All 23 assumption queries on the
nine new modules are grouped in the driver.

Compilation and recursive checking remain pending.
`full_port_complete=false`.
