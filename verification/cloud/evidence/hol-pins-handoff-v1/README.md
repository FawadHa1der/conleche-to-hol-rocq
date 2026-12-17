# Remove duplicate HOL predecessor preparation

The [runner](../../hol_knot_pins.py) reconstructs the reviewed row
166 command chain once. It checks the old receipts using a private
copy of the staging maps and relocates the recovered requests to
the new working directory. The runtime still executes the full
bootstrap and every earlier initializer. The earlier waitpid monitor
remains immutable. The [new entry point](../../hol_pins_exit.py)
pins its code and accepts only the new driver.

The [live comparison](compare_recipes.py) independently prepared
both directory variants. The [result](recipe-parity.json) matched
all 23 predecessor commands, 2,767 inputs and 352 staged files,
including the bootstrap, outputs and search paths after relocation.
The [reviewed preview](reviewed-preview.json) verified the historical
component reviews, audit and process exit and selected rows 167–197.
It bound 182 prior object pairs and selected 31 sources with 155
exports and 60 declarations in 25 commands.

All [45 tests](tests.log) passed. They include rejection of altered
requests and invalid type-variable renamings. The parser checks both
directions of the renaming and rejects overlapping names.

From the repository root, with the same local predecessors, run

```sh
python3 -B verification/cloud/evidence/hol-pins-handoff-v1/compare_recipes.py /workspace/.proof-native/hol-rows-111-166-v8
/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -B -u verification/cloud/hol_knot_pins.py --build /workspace/.proof-native/hol-pins-reviewed-preview-167-197 --through110 /workspace/.proof-native/hol-linux-knot-65-110-v9 a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9 --through166 /workspace/.proof-native/hol-rows-111-166-v8 8e91b39bb52c303eba1396aed8ce5109a92756a958764db0f1b052b6206dea5d --review-sha256 ace94d03b6b4fd32c3932f9b538289f614dc80abaaa5d2aa64fb4ae89fbe193c --last 197
```

These were planning and validation checks only. The next component
requires execution, reconstruction and independent review.

`proof_acceptance=false`, `full_port_complete=false`.
