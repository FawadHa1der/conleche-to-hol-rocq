"""Root source promotion and physical V7 source check; no compiler/origin credit."""
import datetime, fcntl, hashlib, json, os, stat, sys
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
H = E / 'pool-copy0-v6-canonical-promotion-root-v1'
OLD = '51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'
NEW = '809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617'
CHECKED = {}

def need(ok, message):
    if not ok:
        raise ValueError(message)

def identity(s):
    return tuple(getattr(s, 'st_' + k) for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))

def read(p, expected, retain=False):
    p = Path(p)
    need(p.is_absolute() and p.resolve(strict=True) == p, 'canonical path')
    a = p.lstat()
    need(stat.S_ISREG(a.st_mode) and a.st_nlink == 1, 'regular single-link source')
    digest = hashlib.sha256()
    chunks = []
    with p.open('rb') as f:
        need(identity(os.fstat(f.fileno())) == identity(a), 'opened identity')
        while chunk := f.read(1024 * 1024):
            digest.update(chunk)
            if retain:
                chunks.append(chunk)
        need(identity(os.fstat(f.fileno())) == identity(a), 'stable opened identity')
    need(identity(p.lstat()) == identity(a), 'stable path identity')
    need(digest.hexdigest() == expected, 'expected SHA256: ' + str(p))
    CHECKED[str(p)] = expected
    return b''.join(chunks) if retain else a.st_size

def descriptor(p, sha):
    return {'path': str(p), 'sha256': sha}

def doc(p, sha):
    return json.loads(read(p, sha, True))

def main():
    need(sys.flags.isolated and sys.dont_write_bytecode and not sys.flags.optimize, 'selected isolated Python')
    target = R / 'rocq/AguaLArenaPoolCopy0.v'
    retained = E / 'pool-copy0-v6-qed-factor-source-v1/before.v'
    candidate = E / 'pool-copy0-v6-qed-factor-source-v1/AguaLArenaPoolCopy0.v'
    failed = Path('/workspace/.proof-native/linux-persistent-string-promotion-v6/AguaLArenaPoolCopy0.v')
    output = C / 'pool-copy0-v6-qed-factor-canonical-source-promotion-v1.json'
    need(not output.exists(), 'fresh promotion record')
    recipe_path = E / 'pool-copy0-v6-proof-promotion-source-v1/promotion-ready.json'
    recipe_sha = 'f900c6ca65c6c7302546074fd85dbbc382f5a40f60af206fcbe9f3cf2adb7861'
    recipe = doc(recipe_path, recipe_sha)
    plan = doc(recipe['v7_plan']['path'], recipe['v7_plan']['sha256'])
    pins = doc(recipe['v7_pins']['path'], recipe['v7_pins']['sha256'])
    need(plan['module_count'] == len(plan['modules']) == len(pins) == 694, '694 sources')
    need(sum(len(x['imports']) for x in plan['modules'].values()) == 6675, '6675 import edges')
    for ref in (recipe['root_actual_review'], recipe['independent_actual_review'], recipe['independent_source_review'], recipe['root_generation6_preservation']):
        read(ref['path'], ref['sha256'])
    preservation_path = C / 'persistent-string-promotion-generation6-preservation-root-actual-review-v1.json'
    preservation_sha = '563ecd8e55fd038c4b3a535178bfd225ee84935c0b84e14fc14518a9e7fed92c'
    read(preservation_path, preservation_sha)
    peer_path = E / 'persistent-string-promotion-launch-source-v7/independent-review/review.json'
    peer_sha = 'c446fff70e7b4be74cf45a1a40e5e9f4a2d713be06075801caefbe5c42ecaa41'
    peer = doc(peer_path, peer_sha)
    need(peer['source_metadata_review_passed'] is True, 'V7 source peer passed')
    source_paths = {}
    for name, row in plan['modules'].items():
        need(row['sha256'] == pins[name], 'plan-pin agreement')
        p = Path(row['path'])
        source_paths[name] = p if p.is_absolute() else R / p
    need(source_paths['AguaLArenaPoolCopy0'] == target, 'exact canonical target')
    with open('/workspace/.proof-linux/proof.lock', 'a+b') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        before = read(target, OLD, True)
        need(before == read(retained, OLD, True) == read(failed, OLD, True), 'retained canonical and failed source equality')
        new = read(candidate, NEW, True)
        a = before.index(b'Proof.')
        b = before.index(b'Qed.', a) + 4
        c = new.index(b'Qed.', a) + 4
        need(before[:a] == new[:a] and before[b:] == new[c:], 'only first proof body changes')
        for name, p in source_paths.items():
            read(p, OLD if p == target else pins[name])
        before_stat = target.lstat()
        temp = target.with_name('.AguaLArenaPoolCopy0.qed-factor-promotion-v1.tmp')
        with temp.open('xb') as f:
            f.write(new)
            os.fchmod(f.fileno(), stat.S_IMODE(before_stat.st_mode))
            f.flush()
            os.fsync(f.fileno())
        need(identity(target.lstat()) == identity(before_stat), 'canonical identity before replace')
        read(target, OLD)
        os.replace(temp, target)
        directory_fd = os.open(target.parent, os.O_DIRECTORY)
        try:
            os.fsync(directory_fd)
        finally:
            os.close(directory_fd)
        source_bytes = sum(read(p, pins[name]) for name, p in source_paths.items())
        read(retained, OLD)
        read(failed, OLD)
        out = {
            'schema': 'pool_copy0_v6_qed_factor_canonical_source_promotion_v1',
            'issuer': 'root',
            'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
            'canonical_source': descriptor(target, NEW),
            'retained_before_source': descriptor(retained, OLD),
            'failed_build_source': descriptor(failed, OLD),
            'candidate_source': descriptor(candidate, NEW),
            'promotion_ready_recipe': descriptor(recipe_path, recipe_sha),
            'root_actual_preservation': descriptor(preservation_path, preservation_sha),
            'root_failure_preservation': recipe['root_generation6_preservation'],
            'root_actual_candidate_review': recipe['root_actual_review'],
            'independent_actual_candidate_review': recipe['independent_actual_review'],
            'independent_source_candidate_review': recipe['independent_source_review'],
            'v7_plan': recipe['v7_plan'],
            'v7_pins': recipe['v7_pins'],
            'v7_independent_source_review': descriptor(peer_path, peer_sha),
            'all_694_v7_current_source_pins_match': True,
            'physically_checked_current_source_count': 694,
            'physically_checked_current_source_bytes': source_bytes,
            'imports_and_statements_and_second_proof_unchanged': True,
            'only_first_proof_body_changed': True,
            'retained_and_failed_sources_unchanged': True,
            'canonical_promotion_executed': True,
            'shared_lock_held_during_promotion_and_rehash': True,
            'checked_files': dict(sorted(CHECKED.items())),
            'diagnostic_objects_reusable': False,
            'compiler_launch_authorized': False,
            'current_absence_observed': False,
            'whole694_endpoint_accepted': False,
            'recursive_kernel_audit_performed': False,
            'proof_acceptance': False,
            'full_port_complete': False,
            'usable_as_origin': False,
        }
        data = (json.dumps(out, sort_keys=True, indent=2) + '\n').encode()
        with output.open('xb') as f:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        print(json.dumps({'promotion': descriptor(output, hashlib.sha256(data).hexdigest()), 'canonical_sha256': NEW, 'all_694_v7_current_source_pins_match': True, 'source_bytes': source_bytes, 'proof_acceptance': False, 'full_port_complete': False}, sort_keys=True))

if __name__ == '__main__':
    main()
