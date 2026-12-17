# HOL suffix diagnostic for rows 153–166

The [trial](suffixA.log) completed all 58 proof slots, with no failures
or blocked dependencies. The [recheck](suffixA-check.log) reconstructed
the same trace and checked the receipts and pinned search paths.
Compile and link took 3.093 seconds with 1,001 input paths. The run took
381.652 seconds with 1,030 inputs and 366,874,624 bytes of sampled
peak group RSS. The driver kept the 8 GiB disk threshold, 1 GiB RSS
limit and 7 GiB memory reserve.

The [script](check_58.py) reinitializes all 375 pinned static objects
and uses the grouped row 153 proof and original visibility for 14
source units, including two Source_context opens. It checks closed
conclusions, the ten declaration heads and constant and definition
changes. Independent proofs can continue after a failure.
This does not run rows 111–152 in the same process. The production
replay and independent reconstruction remain necessary.

[Checksums](trial.sha256) cover the script and [complete trial](trial.tar.gz).
The archive was compared with disk. In the original scratch layout,
`/workspace/.proof-native/hol-guarded-tail`, place this script next to
the two pinned [choice helpers](../hol-choice-focus-v1/README.md)
and the extracted suffixA directory. At this source revision with all
original prerequisites, run `python3 -B check_58.py --check suffixA`.
Only a diagnostic can be produced.

`eligible_for_registration=false`, `proof_acceptance=false`,
`full_port_complete=false`.
