#!/usr/bin/env python3
"""Independent raw-term/resource/archive corroboration; no proof processes."""
import ast
import hashlib
import json
from pathlib import Path
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / 'verification/cloud'
NATIVE = Path('/workspace/.proof-native')
BUILD = NATIVE / 'hol-linux-table21-v1'
OUT = Path(__file__).with_name('table21-actual-toolchain-review-v1.json')

def require(value, message):
    if not value:
        raise ValueError(message)

def sha(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def read(path):
    return json.loads(Path(path).read_text())

def main():
    require(sys.flags.optimize == 0, 'frozen decoder assertion checks require nonoptimized Python')
    require(not OUT.exists(), 'preserve existing review')
    pins = {
        CLOUD / 'rebuild_hol_table21.py': 'ca43064f4187001f5493bbdfc4f1af6b9960b751d66e9f3168dc356863ddd7ae',
        CLOUD / 'review_hol_table21.py': '20652971975d623aded70309ac2b53a603ae318bd3ecab6f95263ddf512f16f0',
        CLOUD / 'linux_job.py': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
        BUILD / 'table21-result.json': '793bf1c9da007b8fcc544fd570b7783819912d982bd601e30b648c0b14d23016',
        BUILD / 'table21-ledger.json': '3cb4e37b18368477de8568d57c42028bd2ae6db79de813e077141938b862b15d',
        CLOUD / 'evidence/hol-table21-v1-review/actual-table21-review.json': '2e436d2e57d9e1d798a9308109d328730dea3c86f5a270f400757424ddf86c16',
        CLOUD / 'evidence/hol-table21-v1-actual.tar.gz': 'e4bffcb777bee5b45560a18d47390c1d92538ce8f7eda0fcf6ec2fd93cc554c0',
        ROOT / 'verification/logs/hol-native-table21-export-ledger-v1.json': '5a284d3853e66628584236f110152c09a1c4c9232fba6f1e866b10adfbeb3563',
        Path(__file__).with_name('decode_foundation_expected.py'): 'a030ee8d1d950fbad9b9fbd02ba3f8c1876ae2056ca003e63ad9c40fd84e72d1',
    }
    for path, digest in pins.items():
        require(sha(path) == digest, f'changed pinned evidence: {path}')
    result = read(BUILD / 'table21-result.json')
    ledger = read(BUILD / 'table21-ledger.json')
    strict = read(CLOUD / 'evidence/hol-table21-v1-review/actual-table21-review.json')
    require(strict['source_object_executable_receipt_chain_verified'] is True, 'strict source chain not verified')
    require(strict['same_process_relational11_and_all_prior_ledgers_exactly_preserved'] is True, 'strict predecessor not verified')
    require(strict['table21_result_sha256'] == pins[BUILD / 'table21-result.json'], 'strict review result linkage')
    require(len(result['commands']) == 27, 'wrong command count')
    for key in ('full_port_complete', 'port_proof_acceptance', 'historical_registry_identity_claimed',
                'historical_mathematical_compile_argv_recovered'):
        require(result[key] is False, f'overstated boundary {key}')

    # Reconstruct the source-only recipe, without calling any execution helper.
    sys.path.insert(0, str(CLOUD))
    import rebuild_hol_table21 as table
    catalog, prior_units, units, sources, expected, provenance, scopes = table.source_contract(CLOUD)
    require(len(units) == 21 and len(expected) == 122, 'wrong source/export selection')
    for name, path in sources.items():
        require(sha(path) == sha(BUILD / name), f'staged source changed {name}')
    args = [Path(result[k]) for k in ('prefix', 'core_build', 'foundation_build', 'checker5_build',
                                    'base32_build', 'base64_build', 'relational11_build')]
    recipe = table.table21_recipe(*args, BUILD, read(args[1] / 'bootstrap-result.json'),
                                 catalog, prior_units, units, scopes)
    require(len(recipe) == 27, 'unexpected recipe count')
    growing = read(BUILD / 'inputs.json')['inputs']
    receipts, sample_count, output_hashes = [], 0, {}
    for entry, command in zip(result['commands'], recipe):
        attempt = Path(entry['attempt'])
        receipt = read(attempt / 'receipt.json')
        require(sha(attempt / 'receipt.json') == entry['receipt_sha256'], 'receipt hash')
        require(entry['label'] == command['label'] and entry['command'] == command['command'], 'recipe argv')
        require(set(entry['outputs']) == set(command['outputs']), 'recipe output set')
        require(receipt['inputs'] == growing, 'growing input provenance')
        for key in ('command', 'cwd', 'status', 'executable', 'runner_sha256', 'outputs'):
            require(entry[key] == receipt[key], f'entry/receipt {key}')
        require(receipt['cwd'] == str(BUILD), 'wrong cwd')
        require(receipt['status'] == 'command_passed_not_proof_accepted' and receipt['exit_code'] == 0 and receipt['failure'] is None, 'failed command')
        require(receipt['runner_sha256'] == pins[CLOUD / 'linux_job.py'], 'wrong runner')
        require(receipt['policy'] == {'admission': 'headroom >= RSS cap + reserve',
            'live': 'headroom >= reserve; summed process-group RSS <= cap', 'reserve_bytes': 7*1024**3,
            'rss_cap_bytes': 1024**3, 'sampling_seconds': 0.1, 'timeout_seconds': command['seconds'],
            'warning': 'sampling is not an allocation reservation or hard cgroup limit'}, 'policy differs')
        for name, digest in receipt['evidence_files'].items():
            require(Path(name).name == name and sha(attempt / name) == digest, 'evidence hash')
        request = read(attempt / 'request.json')
        for key in ('command', 'cwd', 'executable', 'inputs', 'expected_outputs', 'runner_sha256', 'policy'):
            require(request[key] == receipt[key], f'request/receipt {key}')
        require(set(receipt['expected_outputs']) == set(receipt['outputs']), 'missing outputs')
        for path, digest in {**receipt['outputs'], receipt['executable']['path']: receipt['executable']['sha256']}.items():
            if path not in output_hashes:
                output_hashes[path] = sha(path)
            require(output_hashes[path] == digest, f'artifact changed {path}')
        admission = read(attempt / 'admission.json')
        final = read(attempt / 'final-memory.json')
        samples = [json.loads(line) for line in (attempt / 'samples.jsonl').read_text().splitlines()]
        require(admission['effective_headroom_bytes'] >= 8*1024**3, 'insufficient admission')
        require(receipt['sampled_peak_group_rss_bytes'] == max([0]+[sum(p['rss_bytes'] for p in s['members']) for s in samples]), 'RSS aggregate')
        require(receipt['minimum_headroom_bytes'] == min([admission['effective_headroom_bytes']]+[s['memory']['effective_headroom_bytes'] for s in samples]), 'headroom aggregate')
        require(receipt['elapsed_seconds'] <= command['seconds'], 'elapsed timeout exceeded')
        for sample in samples:
            sample_count += 1
            require(sample['memory']['effective_headroom_bytes'] >= 7*1024**3, 'reserve violated')
            require(sum(p['rss_bytes'] for p in sample['members']) <= 1024**3, 'RSS cap violated')
            require(all(p['pgrp'] == receipt['leader']['pid'] for p in sample['members']), 'foreign group')
            require(sample['elapsed_seconds'] <= command['seconds'], 'sample timeout exceeded')
        require([r['path'] for r in admission['cgroups']] == [r['path'] for r in final['cgroups']], 'cgroup scope changed')
        for before, after in zip(admission['cgroups'], final['cgroups']):
            for event in ('oom', 'oom_kill', 'oom_group_kill'):
                require(before['events'].get(event, 0) == after['events'].get(event, 0), 'visible OOM event')
        growing.update(receipt['outputs'])
        receipts.append(receipt)
    require(growing == result['inputs'], 'final inventory differs')

    # Decode the independently read live log, not the driver's parsed ledger.
    lines = (Path(result['replay_attempt']) / 'command.log').read_text().splitlines()
    final_line = 'CLOUD_TABLE21_PASS exports=122 axioms=3 definitions=1430 rewrites=34 new_definitions=188'
    require(lines[-1] == final_line and lines.count(final_line) == 1, 'final marker')
    require(lines.count('[NATIVE TABLE21 EXPORT AUDIT PASS] closed_exports=122 exactly_three_source_axioms=true') == 1, 'audit marker')
    require(not any(bad in '\n'.join(lines) for bad in ('Fatal error:', 'Error in included file', 'Exception:')), 'runtime error marker')
    exports = [s.removeprefix('[NATIVE TABLE21 EXPORT] ').split() for s in lines if s.startswith('[NATIVE TABLE21 EXPORT] ')]
    require(exports == [[r['name'], r['conclusion_hex']] for r in expected], 'exact export ledger')
    def rows(marker):
        return [s.split('\t')[1:] for s in lines if s.startswith(marker+'\t')]
    require(rows('CLOUD_TABLE21_CLOSED') == [[r['name'], '0', '0'] for r in expected], 'export closure')
    decoder_path = Path(__file__).with_name('decode_foundation_expected.py')
    classes = [n for n in ast.parse(decoder_path.read_text()).body if isinstance(n, ast.ClassDef) and n.name == 'Decoder']
    require(len(classes) == 1, 'decoder selection')
    namespace = {}
    exec(compile(ast.Module(body=classes, type_ignores=[]), str(decoder_path), 'exec'), namespace)
    Decoder = namespace['Decoder']
    sys.setrecursionlimit(10000)
    types, constants = {}, {}
    for i, row in enumerate(rows('CLOUD_TABLE21_TYPE')):
        require(len(row) == 3 and row[0] == str(i), 'type row')
        name = bytes.fromhex(row[1]).decode('ascii')
        require(name not in types and int(row[2]) >= 0, 'type declaration')
        types[name] = int(row[2])
    for i, row in enumerate(rows('CLOUD_TABLE21_CONSTANT')):
        require(len(row) == 3 and row[0] == str(i), 'constant row')
        name = bytes.fromhex(row[1]).decode('ascii')
        require(name not in constants, 'duplicate constant')
        parser = Decoder(bytes.fromhex(row[2]).decode('ascii'))
        constants[name] = parser.ty()
        require(parser.i == len(parser.text), 'trailing constant type')
    def check_type(ty):
        if ty[0] == 'var':
            return
        require(ty[0] == 'con' and ty[1] in types and len(ty[2]) == types[ty[1]], 'unregistered type/arity')
        for arg in ty[2]:
            check_type(arg)
    def instance(schema, actual, subst=None):
        subst = {} if subst is None else subst
        if schema[0] == 'var':
            if schema[1] in subst:
                require(subst[schema[1]] == actual, 'inconsistent type instance')
            else:
                subst[schema[1]] = actual
        else:
            require(actual[:2] == schema[:2] and len(actual[2]) == len(schema[2]), 'constant type instance')
            for left, right in zip(schema[2], actual[2]):
                instance(left, right, subst)
    for ty in constants.values():
        check_type(ty)
    class RegisteredDecoder(Decoder):
        def ty(self):
            answer = super().ty()
            check_type(answer)
            return answer
        def term(self):
            start = self.i
            answer = super().term()
            if self.text[start] == 'c':
                name = Decoder(self.text[start+1:]).atom()
                require(name in constants, 'unregistered constant')
                instance(constants[name], answer[0])
            return answer
    def term(encoded, free):
        parser = RegisteredDecoder(bytes.fromhex(encoded).decode('ascii'))
        ty, actual_free, _ = parser.term()
        require(parser.i == len(parser.text) and ty == ('con', 'bool', ()) and len(actual_free) == free, 'term type/closure')
    for name, encoded in exports:
        term(encoded, 0)
    state = {k: [] for k in ('AXIOM', 'DEFINITION', 'REWRITE')}
    for kind, index, hypotheses, free, encoded in rows('CLOUD_TABLE21_TERM'):
        require(kind in state and int(index) == len(state[kind]) and hypotheses == '0' and int(free) >= 0, 'state theorem row')
        term(encoded, int(free))
        state[kind].append((free, encoded))
    require({k: len(v) for k,v in state.items()} == {'AXIOM': 3, 'DEFINITION': 1430, 'REWRITE': 34}, 'state counts')
    old = {k: [] for k in state}
    for kind, index, hypotheses, free, encoded in rows('CLOUD_RELATIONAL11_TERM'):
        require(int(index) == len(old[kind]) and hypotheses == '0', 'prior state row')
        old[kind].append((free, encoded))
    require(state['AXIOM'] == old['AXIOM'] and state['REWRITE'] == old['REWRITE'], 'prior axioms/rewrites changed')
    require(state['DEFINITION'][188:] == old['DEFINITION'], 'prior definition tail changed')
    for kind in ('TYPE', 'CONSTANT'):
        require({tuple(r[1:]) for r in rows('CLOUD_RELATIONAL11_'+kind)} <= {tuple(r[1:]) for r in rows('CLOUD_TABLE21_'+kind)}, 'prior registry changed')
    require(len(types) == 57 and len(constants) == 1538, 'registry count')

    # Verify every preserved member without extraction, and against live evidence.
    archive_info = read(CLOUD / 'evidence/hol-table21-v1-actual-archive.json')
    archive_path = CLOUD / 'evidence/hol-table21-v1-actual.tar.gz'
    require(archive_info['archive_sha256'] == pins[archive_path], 'archive manifest hash')
    with tarfile.open(archive_path, 'r:gz') as archive:
        members = [m for m in archive.getmembers() if m.isfile()]
        require(len(members) == len({m.name for m in members}) == archive_info['file_count'] == 239, 'archive member count')
        require({m.name for m in members} == set(archive_info['files']), 'archive manifest set')
        for member in members:
            info = archive_info['files'][member.name]
            require(member.size == info['size'], 'archive member size')
            require(hashlib.file_digest(archive.extractfile(member), 'sha256').hexdigest() == info['sha256'], 'archive member hash')
            require(sha(NATIVE / member.name) == info['sha256'], 'archive/live evidence mismatch')
    for path, digest in pins.items():
        require(sha(path) == digest, f'review input changed: {path}')
    report = {
        'schema': 'hol_table21_independent_raw_actual_corroboration_v1', 'reviewer': '/root/toolchain',
        'status': 'table21_exact_sources_recipe_receipts_raw_terms_resources_archive_corroborated',
        'review_script_sha256': sha(__file__), 'pinned_inputs': {str(p): h for p,h in pins.items()},
        'command_count': len(receipts), 'source_units': 21, 'export_count': len(exports),
        'state_counts': {k: len(v) for k,v in state.items()}, 'new_definitions_observed': 188,
        'type_count': len(types), 'constant_count': len(constants), 'resource_sample_count': sample_count,
        'archive_members_rehashed_and_live_matched': 239,
        'all_export_and_state_terms_independently_decoded': True,
        'term_applications_types_free_variables_and_registered_symbols_checked': True,
        'ordered_prior_axioms_rewrites_definition_tail_and_registries_preserved': True,
        'all27_recipe_argv_receipts_requests_evidence_files_outputs_and_resources_checked': True,
        'maximum_sampled_group_rss_bytes': max(r['sampled_peak_group_rss_bytes'] for r in receipts),
        'minimum_effective_headroom_bytes': min(r['minimum_headroom_bytes'] for r in receipts),
        'runtime_elapsed_seconds': receipts[-1]['elapsed_seconds'],
        'full_input_prefix_rehash': 'Bound to separately completed strict review 2e436d2e; not redundantly reread here.',
        'compiler_HOL_or_kernel_launched': False, 'proof_lock_acquired': False,
        'full_port_complete': False, 'port_proof_acceptance': False,
        'historical_registry_identity_claimed': False, 'historical_mathematical_compile_argv_recovered': False,
        'scope': '21 exact mathematical units after prior129, yielding fresh prefix150. No registry446, stage2, full correspondence or complete port claim.'}
    with OUT.open('x') as out:
        json.dump(report, out, indent=2, sort_keys=True)
        out.write('\n')
    print(json.dumps({'path': str(OUT.relative_to(ROOT)), 'sha256': sha(OUT), 'status': report['status'],
                      'resource_samples': sample_count, 'exports': len(exports), 'archive_files': 239}))

if __name__ == '__main__':
    main()
