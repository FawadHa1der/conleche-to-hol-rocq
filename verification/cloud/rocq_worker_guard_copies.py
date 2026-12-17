"""Reversibly retire reviewed worker retry object duplicates only.

Keep all staged sources (including both coqdep inputs), failed work,
compiler outputs and every command's inputs. See the review beside PLAN.
Run only with all proof jobs, storage tools and historical readers idle.
"""
import argparse
from contextlib import ExitStack
import fcntl
import os
from pathlib import Path
import re
import sys

from linux_job import DEFAULT_LOCK
import rocq_diagnostic_archive as retry
from rocq_diagnostic_archive import digest, directory, encode, need, parse
from rocq_refused_copies import BASE, EVIDENCE, FLAGS, committed
from rocq_staged_sources import PROTECTED, roundtrip
from rocq_startup_copies import SHA256, check_rows, matches, metadata, single_file
from rocq_superseded_copies import BASE_ARCHIVE, change, compare

FOLDER = EVIDENCE / 'agua-worker-guard-copies-v1'
MANIFEST = FOLDER / 'manifest.json'
MANIFEST_PIN = '4563ee7feecb61f7e3410d17e344be2a5c3f7fe149c19861b14dfa435aef0679'
PLAN = FOLDER / 'plan.json'
AUDIT = 'agua-worker-call-audit-v1'
AUDIT_MODULES, AUDIT_INPUTS, AUDIT_ROOTS = 7186, 14380, 112
AUDIT_PINS = {
    'driver-exit.json': 'ceb6dadc39587496bc1d912e8f3cea5287392d9da3169f469565eaad37e38942',
    'kernel-receipt.json': 'ccac8b2e7d8db8e05a13ff314a5605af4d17a70a8928428b2be50ec48d77a2d8',
    'inspect-finish.log': 'f50cbec80397e74a54b986fdc1fcbebe92db53afc0df725970eaca0794325686',
    'check-origins.log': 'f5cb845919a5f950eb4a446bf86d3f31a87fd168a5787b5f9340a4b11c56f50a',
}
CATEGORIES = ('Axioms:', 'Constants/Inductives relying on type-in-type:',
              'Constants/Inductives relying on unsafe (co)fixpoints:',
              'Inductives whose positivity is assumed:')
# A new selection requires a new reviewed tool and index. Never discover
# candidates from directory contents or use a successor as the recovery root.
CANDIDATES = {
    'agua-worker-nstr-entry-v1': '8bb591322807e27041d8748f5b2f22e15e7138bc86240023c12551c0dbd96576',
}
SIDECARS = {'archive.json', 'driver-exit.json', 'check-origins.log'}


def review(checksum):
    need(checksum == MANIFEST_PIN, 'unreviewed manifest hash')
    doc = parse(committed(MANIFEST, checksum))
    focus = doc['current']
    trials = doc['superseded']
    need(doc == dict(schema=1, audit=AUDIT, current=focus, superseded=trials,
                     pins=doc['pins'], **FLAGS) and all(doc[k] is False for k in FLAGS),
         'unexpected manifest')
    need(trials == CANDIDATES and trials and AUDIT not in trials and PROTECTED.isdisjoint(trials),
         'wrong roster or protected build')
    need(re.fullmatch(r'agua-worker-nstr-entry-v[1-9][0-9]*', focus)
         and focus not in trials and focus not in PROTECTED
         and all(int(focus.rsplit('-v', 1)[1]) > int(n.rsplit('-v', 1)[1]) for n in trials),
         'expected a later, independent compiler selection')
    need(doc['pins'].keys() == (trials.keys() | {focus}), 'wrong sidecar roster')
    for name, pins in doc['pins'].items():
        need(pins.keys() == SIDECARS and all(SHA256.fullmatch(h) for h in pins.values()),
             'incomplete sidecar pins')
    return doc


def checked_exit(raw, wait, code):
    result = parse(raw)
    need(wait['kind'] == 'linux-driver-waitpid' and wait['wait_status'] == code * 256
         and wait['signal'] is None and wait['exit_code'] == code and digest(raw) == wait['result_sha256']
         and all(d[k] is False for d in (result, wait) for k in FLAGS), 'wrong final status')
    return result


def checked_origins(name, summary, reused, new, total):
    rows = summary['origins']
    need(summary['proof_job_run'] is False and all(summary[k] is False for k in FLAGS)
         and len(rows) == 1 and rows[0] == dict(origin=str(BASE/name), plan_modules=total,
            copied_original_compiles=reused, verified_successful_compiles=reused+new,
            missing_success_markers=total-reused-new), 'wrong origin check: '+name)


def recovery(fd):
    docs = {k: committed(EVIDENCE / AUDIT / k, pin) for k,pin in AUDIT_PINS.items()}
    wait = parse(docs['driver-exit.json'])
    result = checked_exit(single_file(fd, 'result.json'), wait, 0)
    checked_origins(AUDIT, parse(docs['check-origins.log']), AUDIT_MODULES, 0, AUDIT_MODULES)
    need(result['status'] == 'recursive_kernel_checked_not_correspondence_accepted'
         and result['recursive_kernel_checked'] is True and result['compile_only'] is False
         and result['partial_certificate_issued'] is False
         and result['assumption_categories'] == dict.fromkeys(CATEGORIES, 'empty'), 'wrong audit result')
    root = BASE / AUDIT
    ref = result['kernel_receipt']
    path = Path(ref['receipt'])
    need(ref == result['commands'][-1] and ref['receipt_sha256'] == AUDIT_PINS['kernel-receipt.json']
         and path.parent.parent == root / 'evidence' and path.name == 'receipt.json', 'wrong receipt')
    with directory(path.parent) as attempt:
        need(single_file(attempt, path.name) == docs['kernel-receipt.json'],
             'audit receipt changed')
    rc = parse(docs['kernel-receipt.json'])
    need(rc['status'] == 'command_passed_not_proof_accepted' and rc['failure'] is None
         and rc['exit_code'] == 0 and rc['cwd'] == str(root)
         and Path(rc['command'][0]).name == 'coqchk' and rc['command'][1:5] == ['-o','-R','.','ConLeche']
         and len(rc['command']) == AUDIT_ROOTS + 5 and all(rc[k] is False for k in FLAGS),
         'unexpected audit command')
    inputs = rc['inputs']
    modules = result['reused_modules']
    need(len(inputs) == AUDIT_INPUTS and len(set(modules)) == len(modules) == AUDIT_MODULES
         and not result['compiled_modules'] and not result['failed_modules'] and not result['blocked_modules'],
         'wrong audited closure')
    return {m+'.vo': (inputs[str(root/(m+'.vo'))], inputs[str(root/(m+'.v'))]) for m in modules}


def archived(name, manifest, base):
    docs = {k: parse(committed(EVIDENCE/name/k, pin)) for k,pin in manifest['pins'][name].items()}
    record = docs['archive.json']
    pin = record['archive_sha256']
    need(record['build'] == name and record['base_sha256'] == retry.V4 and SHA256.fullmatch(pin)
         and (name == manifest['current'] or pin == CANDIDATES[name]), 'unreviewed archive')
    raw = committed(EVIDENCE/name/'build.retry.xz', pin)
    root, tree = retry.decode(base, retry.V4, raw)
    need(root == name and record['archive_bytes'] == len(raw), 'archive name or length')
    stats = retry.validate(name, tree)
    need(all(record[k] == v for k,v in stats.items()), 'archive summary mismatch')
    result = checked_exit(tree['result.json'].data, docs['driver-exit.json'],
                          1 if stats['failed'] or stats['resource_stop'] else 0)
    checked_origins(name, docs['check-origins.log'], stats['reused'], stats['new'], stats['modules'])
    return tree, result


def current_objects(name, fd, manifest, base):
    # A failed partial selection is enough if its *successful* markers
    # actually cover each object being retired. Require all its own
    # successful outputs, controls, direct inputs and sources to be live.
    tree, result = archived(name, manifest, base)
    actual, objects = retry.scan_fd(fd, objects=True)
    need(actual == tree, 'current build differs from archive')
    retry.validate(name, actual, objects)
    return {m+'.vo': (objects[m+'.vo'], digest(tree[m+'.v'].data))
            for m in result['compiled_modules'] + result['reused_modules']}


def select(name, tree, result, audited):
    need(name in CANDIDATES and result['status'] == 'failed' and result['compile_only'] is True
         and result['recursive_kernel_checked'] is False, 'not a failed candidate')
    identity = parse(tree['identity.json'].data)
    need([r['path'] for r in identity['origins']] == [str(BASE/AUDIT)], 'not the sole audited origin')
    protected = set()
    for ref in result['commands']:
        rc = parse(tree[str(Path(ref['receipt']).relative_to(BASE/name))].data)
        need(rc['cwd'] == str(BASE/name), 'foreign build')
        for path in (*rc['inputs'], *rc['expected_outputs'], *rc.get('outputs', {})):
            need(Path(path).parent == BASE/name or Path(path).parent == BASE/name/'controls',
                 'foreign input or output')
            protected.add(Path(path).name)
    rows = {}
    for m in result['reused_modules']:
        leaf = m + '.vo'
        marker = parse(tree['compiled/'+m+'.json'].data)
        need(marker['kind'] == 'reused_successful_linux_compile' and m not in result['compiled_modules'],
             'not an imported object')
        pair = marker['object_sha256'], marker['source_sha256']
        if leaf not in protected and audited.get(leaf) == pair:
            rows[leaf] = pair[0]
    need(rows, 'no eligible duplicates')
    return rows


def inspect(name, fd, base, anchor, audited, current, manifest, saved, action):
    tree, result = archived(name, manifest, base)
    candidates = select(name, tree, result, audited)
    if current is not None:
        need(all(current.get(leaf) == audited[leaf] for leaf in candidates), 'missing later compiler coverage')
    actual, objects = retry.scan_fd(fd, objects=True)
    matches(tree, actual, action)
    if saved is not None:
        check_rows(saved, candidates)
    retry.validate(name, actual, {**candidates, **objects} if saved is not None else objects)
    rows, pending = {}, []
    for leaf, key in sorted(candidates.items()):
        need(digest(single_file(anchor, leaf[:-1])) == audited[leaf][1],
             'audit source differs: ' + leaf)
        _, rows[leaf], sig = compare(fd, anchor, leaf, key, None if saved is None else saved[leaf])
        need((sig is not None) == (leaf in objects), 'changed working inventory')
        if (action == 'retire' and sig is not None) or (action in ('restore', 'check') and sig is None):
            pending.append(leaf)
    return rows, pending, tree[''].mtime


def attached(name, fd):
    with directory(BASE / name) as current:
        need(os.path.samestat(os.fstat(current), os.fstat(fd)), 'moved directory')


def execute(action, manifest_sha256, checksum=None, apply=False, only=None):
    need(action in ('plan', 'retire', 'restore') and
         (not (checksum or apply or only) if action == 'plan'
          else isinstance(checksum, str) and SHA256.fullmatch(checksum)), 'invalid request')
    with ExitStack() as stack:
        lock_dir = stack.enter_context(directory(DEFAULT_LOCK.parent))
        lock = stack.enter_context(os.fdopen(os.open(DEFAULT_LOCK.name, retry.READ, dir_fd=lock_dir), 'rb'))
        metadata(os.fstat(lock.fileno()))
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        native = stack.enter_context(directory(BASE))
        fcntl.flock(native, fcntl.LOCK_EX | fcntl.LOCK_NB)
        manifest = review(manifest_sha256)
        need(only is None or only in CANDIDATES, 'unreviewed trial')
        anchor = stack.enter_context(directory(BASE/AUDIT))
        audited = recovery(anchor)
        _, base = retry.read_base(committed(BASE_ARCHIVE, retry.V4))
        current = None
        focus = manifest['current']
        if action != 'restore':
            successor = stack.enter_context(directory(BASE/focus))
            current = current_objects(focus, successor, manifest, base)
        saved = None if action == 'plan' else parse(committed(PLAN, checksum))['copies']
        need(saved is None or saved.keys() == CANDIDATES.keys(), 'wrong plan roster')
        copies = {} if saved is None else dict(saved)
        targets = {n:stack.enter_context(directory(BASE/n))
                   for n in CANDIDATES if only in (None,n)}
        fds = [native, anchor, *targets.values()] + ([] if current is None else [successor])
        stats = [os.fstat(fd) for fd in fds]
        need(len({s.st_ino for s in stats}) == len(stats) and len({s.st_dev for s in stats}) == 1,
             'aliased builds or different filesystems')
        pending, stamps, probes = {}, {}, {}
        space = os.fstatvfs(native)
        blocks = files = 0
        for name, fd in targets.items():
            copies[name], pending[name], stamps[name] = inspect(name, fd, base, anchor, audited, current,
                manifest, None if saved is None else saved[name], action)
            for leaf in pending[name]:
                _, mode, stamp, size = copies[name][leaf]
                probes.setdefault(mode, stamp)
                blocks += (size + space.f_frsize - 1) // space.f_frsize
                files += 1
        index = dict(schema=1, audit=AUDIT, bindings=AUDIT_PINS, manifest_sha256=manifest_sha256,
                     base=retry.V4, copies=copies, **FLAGS)
        if action == 'plan':
            return index
        need(digest(encode(index)+b'\n') == checksum, 'different recovery plan')
        if apply:
            if files and action == 'restore':
                need(blocks < space.f_bavail and files < space.f_favail, 'insufficient recovery space')
            if action == 'retire':
                for mode, stamp in probes.items():
                    roundtrip(native, mode, stamp)
            for name,fd in targets.items():
                attached(AUDIT, anchor)
                attached(name, fd)
                if current is not None:
                    attached(focus, successor)
                change(name, fd, native, anchor, copies[name], pending[name], stamps[name], action == 'retire')
                attached(name, fd)
                rows, remaining, _ = inspect(name, fd, base, anchor, audited, current, manifest,
                                             copies[name], action if action == 'retire' else 'check')
                need(rows == copies[name] and not remaining, 'incomplete update')
            attached(AUDIT, anchor)
            need(recovery(anchor) == audited, 'changed audit')
            if current is not None:
                attached(focus, successor)
                need(current_objects(focus, successor, manifest, base) == current, 'changed successor')
        return dict(action=action, applied=apply, only=only, plan_sha256=checksum,
                    changes={k:len(v) for k,v in pending.items()},
                    bytes=sum(copies[n][f][-1] for n,p in pending.items() for f in p), **FLAGS)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('plan', 'retire', 'restore'))
    parser.add_argument('--manifest-sha256', required=True)
    parser.add_argument('--sha256')
    parser.add_argument('--only')
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    sys.stdout.buffer.write(encode(execute(args.action, args.manifest_sha256, args.sha256,
                                           args.apply, args.only)) + b'\n')
