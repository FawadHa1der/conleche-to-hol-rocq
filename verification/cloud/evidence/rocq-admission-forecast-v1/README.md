# Memory before staging and at kernel admission

Run the [read-only forecast](../../rocq_admission_forecast.py) before
launching a large joint check from the repository root.

```sh
python3 -B verification/cloud/rocq_admission_forecast.py --profile agua-effects
(cd verification/cloud && python3 -B -m unittest -v test_rocq_admission_forecast)
```

The utility takes the largest drop in available headroom between
preflight and kernel admission on two launches of the same graph.
The [first launch](../agua-effects-audit-v1/README.md) verified the
compiler receipts but was refused admission. Its [measurement](agua-effects-audit-v1.json)
matches the admission file in the archived attempt
`20261216T212057-03aa8ab33ec645d4884946118c8f3510`.
The [second measurement](agua-effects-audit-v2.json) matches
the [first saved prefix](../agua-effects-audit-v2/progress/000-admission.json.gz)
after decompression. It followed advisory cache release on idle files.

| Attempt | Preflight GiB | At admission GiB | Drop GiB | Margin at 21 GiB |
| --- | ---: | ---: | ---: | ---: |
| First | 23.34 | 19.24 | 4.10 | −1.76 |
| Second | 28.50 | 23.79 | 4.70 | +2.79 |

The [comparison](comparison.json) uses the same two observations
for calibration and comparison. It is retrospective. Future graph
sizes, other activity and file cache state can change the cost.
A negative estimated margin signals a risk of repeated staging.
The forecast neither changes the runner policy nor authorizes a
kernel start. It takes no credit for potentially reclaimable cache.
The [six tests](tests.log) include mutated measurements, threshold
boundaries, invalid inputs and negative observed cost. No proof
result is implied. `full_port_complete=false`.
