"""Compare both planners against the archived fourth-to-fifth retry.

Run from this directory, with the original generated sources restored.
Only the source plans, source files and hashes are used. No proof credit.
"""
from pathlib import Path
import json
import sys
from time import perf_counter

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from rocq_dependencies import plan
from rocq_fixed_retry import fixed_graph
from rocq_plan_delta import digest, encode, pack, unpack


def check(value, label):
    if not value:
        raise ValueError(label)


def benchmark():
    e = HERE.parent
    generated = Path('/workspace/.proof-native')
    roots = [e / 'name-promotion-control-f7-independent-source-v2/generated-source-snapshots']
    roots.extend(generated / d for d in ['linux-generated', 'checker-byte-groups-v1', 'checker-link-segments-v3'])
    base = (e / 'agua-elf-request-rows-v1/plan.json').read_bytes()
    via, _ = unpack(base, json.loads((e / 'agua-output-report-v1/delta.json').read_bytes()))
    previous, _ = unpack(via, json.loads((e / 'agua-live-rows-v4/delta.json').read_bytes()))
    delta = (e / 'agua-live-rows-v5/delta.json').read_bytes()
    expected = unpack(via, json.loads(delta))
    pin = '31d65da2e9f087e25bda3cefc032c70791be63585217c017a7c0b6183d77c9f2'
    check(digest(previous) == pin, 'wrong preceding selection')
    check(digest(expected[0]) == 'a2dae209c3e191d2ee89822d85e5ae742171e8f1ebda087c34c7f5d9191a456d',
          'wrong reference plan')
    targets = json.loads(previous)['targets']

    def complete():
        graph = plan(targets, extra_roots=roots)
        return encode(graph), encode({n:v['sha256'] for n,v in graph['modules'].items()})

    def retry():
        return fixed_graph(previous, pin, ['AguaLPendingWorkerPoolRows'], extra_roots=roots)

    # Warm source pages before timing full planning, and measure the retry again afterwards.
    times = []
    for planner in (retry, complete, retry):
        start = perf_counter()
        pair = planner()
        emitted = encode(pack(via, *pair))
        seconds = perf_counter() - start
        check(pair == expected and emitted == delta, 'plan, pins or delta changed')
        times.append([planner.__name__, seconds])
    print(json.dumps(dict(measurements_seconds=times, sources=len(json.loads(expected[1])),
                          plan_sha256=digest(expected[0]), pins_sha256=digest(expected[1]),
                          delta_sha256=digest(delta), all_byte_identical=True,
                          proof_acceptance=False, full_port_complete=False), indent=2))


if __name__ == '__main__':
    benchmark()
