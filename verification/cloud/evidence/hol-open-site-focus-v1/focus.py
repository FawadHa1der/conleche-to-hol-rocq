#!/usr/bin/env python3
"""Small diagnostic for the parameterized declaration at row 115.
Run from the checkout root. Replay the first 31 pinned initializers and
the original supporting definitions, then observe only this declaration.
No registration credit or substitution for full replay.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import traceback

sys.dont_write_bytecode = True
sys.setrecursionlimit(10000)
CLOUD = Path.cwd() / 'verification/cloud'
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(CLOUD))
import hol_knot_extension as ext
from hol_knot_extension import knot, require, s2
import hol_knot_open_site as site

NATIVE = Path('/workspace/.proof-native')
PRIOR = (NATIVE / 'hol-linux-knot-65-110-v9',
         'a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9')
FLAGS = dict(diagnostic_only=True, proof_acceptance=False, full_port_complete=False,
             eligible_for_registration=False)
SOURCES = {
    'source_inference': '9c8d2e352861c89a11027ee76b693c30c1733aeea4602f02464ddc53a1a04801',
    'source_cached_control': '6e91df0be3284bb0a1094cc6d84339d916c0b5e6c156531884ad7a33eb7ded17',
    'source_cached_calls': '758855de474624d29c5c85776d113e2d5a0fc444885dd3826ca6a317dad4d704',
    'source_cached_comparison_lists': 'bef4bdf339b683dd25e552b6b34ca2208497daa3270baed858519a45b7fc2f86',
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encode(obj):
    return (json.dumps(obj, indent=2, sort_keys=True) + '\n').encode()


def assemble():
    inputs = {}
    prior = NATIVE / 'hol-rows-111-166-v6/knot-plan.json'
    baseline = CLOUD / 'hol_stage2_single.ml'
    helpers = {prior: '489e8ef9109db36edfd5f2140e4e61c1513efd91688bfea9d6e6d8daf9153dfe',
               baseline:'e770fb38a5d3730f2d6ff129f8f86caa272308e8ecebc9be946b65577f54db3f',
               Path(site.__file__):'b401a42ec6831831327c2d13b683951fdc6ffa97ccc7c9d3e5d587ff09870623',
               knot.TEMPLATE:knot.PINS[knot.TEMPLATE]}
    originals = {k:Path('hol-light',k+'.ml').resolve() for k in SOURCES}
    ext.bind(inputs, {**helpers, **{v:SOURCES[k] for k,v in originals.items()}})
    ext.bind(inputs, {Path(__file__).resolve():knot.sha(__file__)})
    binding = json.loads(prior.read_bytes())['expected_exact_declaration_bindings'][16]
    plan = dict(first=115, last=115, ordered_sources=[], expected_exact_exports=[],
                expected_type_bindings=[], expected_type_witnesses=[],
                expected_exact_declaration_bindings=[binding], **FLAGS)
    require(site.selected(plan), 'wrong row')
    def lines(key, first, last):
        return ''.join(originals[key].read_text().splitlines(True)[first-1:last])
    definitions = (lines('source_inference',15,28) +
                   lines('source_cached_control',6,7) + lines('source_cached_control',10,11) +
                   lines('source_cached_calls',36,39))
    declaration = lines('source_cached_comparison_lists',29,31)
    require(declaration == 'let ' + binding['local_name'] +
            ' = new_recursive_definition option_RECURSION\n ' + chr(96) +
            binding['quotation'] + chr(96) + ';;\n', 'declaration mismatch')
    prefix,rest = baseline.read_text().split('let registry phase expected =')
    observer = site.render(plan)
    # This diagnostic imports the actual renderer. Do not invent load records.
    return inputs, {
        'site_setup.ml':(prefix + ';;\n' + definitions +
                         '\nlet () = check_state (); emit_state "BEFORE";;\n').encode(),
        'source_cached_comparison_lists.ml':('open Hol_fast;;\n' + declaration).encode(),
        'site_observer.ml':observer,
        'site_final.ml':b'let () = Site_setup.check_state (); Site_setup.emit_state "AFTER";;\n',
    }, plan


def recipe(build, pins, files):
    """Reuse only pinned .cmo/.cmi inputs. All original initializers run from scratch."""
    root, sha = PRIOR
    prior = root / 'knot-result.json'
    accepted = json.loads(ext.checked_bytes(prior, sha))
    pins[str(prior)] = sha
    link, = [j['command'] for j in accepted['commands'] if j['label'] == 'link']
    arith, = [j['command'] for j in accepted['commands'] if j['label'] == 'compile_Hol_knot_arithmetic']
    env = [arg.replace(str(root), str(build)) for arg in link[:12]]
    ocaml = Path(link[12])
    lib = ocaml.parents[1] / 'lib'
    objects = [Path(x) for x in link if x.endswith('.cmo')]
    end = 'checker5_ledger'
    last, = [i for i, x in enumerate(objects) if x.stem == end]
    objects = objects[:last+1]
    require(len(objects) == 31, 'unexpected object count ' + str(len(objects)))
    dirs = [lib / 'ocaml', lib / 'ocaml/unix', lib / 'zarith', lib / 'ocaml/dynlink',
            *dict.fromkeys(p.parent for p in objects)]
    search = {*dirs, lib / 'camlp5', lib / 'stublibs', lib / 'ocaml/stublibs', build}
    tools = [Path('/usr/bin/env'), Path('/bin/sh'), ocaml, ocaml.parent / 'camlp5r',
             ocaml.parent / 'ocamlrun']
    aliases = {p:p.resolve(strict=True) for p in tools}
    allowed = accepted['inputs']
    for p, h in allowed.items():
        path = Path(p)
        if path.parent in search and (path.suffix in ('.cmi','.cmo','.so','.cma') or path.name == 'ld.conf'):
            pins[p] = h
    for path in [*aliases.values(), *objects, *(x.with_suffix('.cmi') for x in objects)]:
        pins[str(path)] = allowed[str(path)]
    ext.bind(pins, {Path(k):v for k,v in pins.items()})
    for path in (s2.CLOUD / 'linux_job.py', s2.CLOUD / 'hol_evidence.py'):
        ext.bind(pins, {path:s2.PINS[path]})
    command = env + [str(ocaml), '-g', '-w', '-a']
    for directory in dirs:
        command += ['-I', str(directory)]
    command += ['-pp', arith[arith.index('-pp') + 1], 'unix.cma', 'zarith.cma',
                str(lib / 'ocaml/dynlink/dynlink.cma'), *map(str, objects),
                *files, '-o', 'focus.byte']
    outputs = [str(build / (name[:-3] + suffix)) for name in files for suffix in ('.cmi','.cmo')]
    binary = str(build / 'focus.byte')
    execute = env + [str(ocaml.parent / 'ocamlrun'), '-b', binary]
    return [dict(label='compile_link', command=command, outputs=outputs+[binary], seconds=120),
            dict(label='focus', command=execute, outputs=[], seconds=240)], search, aliases


def verify(lines, plan):
    passed = [i for i,s in enumerate(lines) if s.startswith('CLOUD_CHECKER5_PASS exports=40 ')]
    first, = [i for i,s in enumerate(lines) if s.startswith('CLOUD_STAGE2_STATE_TERM\tBEFORE\tAXIOM\t0\t')]
    last, = [i for i,s in enumerate(lines) if s.startswith('CLOUD_STAGE2_STATE_TERM\tAFTER\tAXIOM\t0\t')]
    end, = [i for i,s in enumerate(lines) if s.startswith('CLOUD_STAGE2_STATE_END\tBEFORE\t')]
    require(len(passed)==1 and passed[0] < first < end < last, 'missing prerequisite')
    before = knot.final_state(lines[first:end+1], 'BEFORE')
    after = knot.final_state(lines[last:], 'AFTER')
    positions = [i for i,s in enumerate(lines) if s.startswith('NEXT_')]
    require(all(end < i < last for i in positions), 'misplaced event')
    records = [lines[i].split('\t') for i in positions]
    records, extra = site.verify(records, after, plan)
    tags = [r[0] for r in records]
    require(extra is not None and tags in (['NEXT_HEAD','NEXT_RENAME','NEXT_DECLARATION','NEXT_COMPLETE'],
                                          ['NEXT_HEAD','NEXT_DECLARATION','NEXT_COMPLETE'])
            and records[-1] == ['NEXT_COMPLETE'], 'unexpected declaration trace')
    # The complete primitive body must equal the clausewise generalization.
    result = knot.check_delta(before, after, plan, {site.NAME:records[-2][-1]}, {})
    require(result['new_constants'] == result['new_definitions'] == 1, 'wrong delta')
    return dict(public_sha256=digest(bytes.fromhex(extra['public'])), events=tags,
                open_sha256=digest(bytes.fromhex(extra['opened'])),
                closure_sha256=digest(bytes.fromhex(records[-2][-1])), registrations=result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--execute', metavar='NAME')
    group.add_argument('--check', metavar='NAME')
    args = parser.parse_args()
    pins, files, plan = assemble()
    summary = dict(plan=plan, **FLAGS)
    print(json.dumps({**FLAGS, 'files':len(files), 'declaration':site.NAME}), flush=True)
    if args.check is None and args.execute is None:
        return 0
    name = args.check if args.check is not None else args.execute
    require(re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_-]*',name), 'simple name required')
    build = NATIVE / 'hol-head-design' / name
    require(build.resolve() == build and build.exists() == bool(args.check), 'wrong build path')
    jobs, search, aliases = recipe(build, pins, files)
    result_path = build / 'focus-result.json'
    manifest = {**summary, 'status':'incomplete', 'inputs':pins, 'commands':[]}
    if args.check:
        manifest = json.loads(result_path.read_bytes())
        require(all(manifest[k] == v for k, v in summary.items()) and manifest['status'] == 'diagnostic_only',
                'wrong focus request')
    else:
        build.mkdir()
    try:
        if not args.check:
            for d in ('runtime-home','runtime-tmp'):
                (build / d).mkdir()
        for filename, content in {**files, 'focus-plan.json':encode(summary)}.items():
            path = build / filename
            if not args.check:
                with path.open('xb') as out:
                    out.write(content)
            require(not path.is_symlink() and path.read_bytes() == content, 'wrong source ' + filename)
            pins[str(path)] = digest(content)
        initial = pins.copy()
        if not args.check:
            for job in jobs:
                s2.check_search(search, aliases, pins)
                require(shutil.disk_usage(build).free >= 2 * knot.GIB, 'disk headroom')
                attempt, receipt = knot.run(job['command'],build,build/'evidence',list(pins),
                                            job['outputs'],job['seconds'],knot.GIB,7*knot.GIB)
                manifest['commands'].append(knot.hol_evidence.command_record(job['label'],attempt,receipt))
                print(job['label'], attempt, receipt['status'], flush=True)
                require(receipt['status'] == 'command_passed_not_proof_accepted'
                        and receipt['inputs'] == pins, 'failed command or changed inputs')
                pins.update(receipt['outputs'])
        logs = ext.predecessor.check_commands(build, jobs, manifest['commands'], initial)
        require(initial == manifest['inputs'], 'changed input map')
        s2.check_search(search, aliases, initial)
        report = verify(logs[-1].read_text().splitlines(), plan)
        if args.check:
            require(manifest['observations'] == report, 'different diagnosis')
        else:
            manifest.update(status='diagnostic_only', observations=report)
        print(json.dumps(report, indent=2), flush=True)
        return 0
    except BaseException:
        manifest['exception'] = traceback.format_exc()
        raise
    finally:
        if not args.check:
            knot.exclusive_json(result_path, manifest)


if __name__ == '__main__':
    sys.exit(main())

