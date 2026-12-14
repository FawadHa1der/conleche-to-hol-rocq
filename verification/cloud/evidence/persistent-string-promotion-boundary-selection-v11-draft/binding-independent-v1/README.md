# Concrete binder source review

The actual placed binder `696e84ba…` passed 147 source checks. Only `D` and `DRIVER` assignment values change; all other bytes and all functions are unchanged. Nine fixed metadata leaves were reauthenticated, including the exact historical decoder receipt. All nine remain in the retained old selection. The retargeted driver was also reauthenticated. The concrete source map contains the binder only; required input pins and offline evidence are separately named.

The first check stopped at the generic root review because the harness incorrectly expected an unscoped `source_review_passed` field. The root correctly used `scoped_source_review_passed` for the two reviewed generation APIs. `check.py` and its actual exit-1 return are preserved. `check-v2.py` validates the exact scoped root/peer/API join and passed; no production source was changed.

The pure source generator was invoked under observation guards to compare held bytes with the actual placed binder. The binder's functions were never invoked. No binding, history, capture, current absence observation, or proof authority was created.
