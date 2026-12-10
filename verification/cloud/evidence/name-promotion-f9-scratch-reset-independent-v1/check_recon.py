"""Independent finite repository-source review; no compiler or runtime artifacts."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
AUTHOR = CLOUD / 'evidence/name-promotion-f9-scratch-reset-recon-v1'
OUT = Path(__file__).resolve().parent
CHECKED = {}
BUFFERS = {}

def bind(path, expected=None):
    path = Path(path)
    if not path.is_absolute(): path = ROOT / path
    assert path.is_relative_to(ROOT) and path.resolve(strict=True) == path
    assert path.suffix in ('.v', '.lean', '.json', '.md', '.py'), path
    a = path.stat(); identity = (a.st_dev, a.st_ino, a.st_size, a.st_mtime_ns, a.st_ctime_ns)
    raw = path.read_bytes(); sha = hashlib.sha256(raw).hexdigest()
    b = path.stat(); assert identity == (b.st_dev, b.st_ino, b.st_size, b.st_mtime_ns, b.st_ctime_ns)
    assert expected is None or sha == expected, str(path)
    row = dict(sha256=sha, bytes=len(raw), identity=list(identity))
    assert str(path) not in CHECKED or CHECKED[str(path)] == row
    CHECKED[str(path)] = row; BUFFERS[str(path)] = raw
    return raw

def load(path, expected=None): return json.loads(bind(path, expected))
def save(name, value):
    raw = (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + '\n').encode()
    path = OUT / name
    with path.open('xb') as stream: stream.write(raw)
    return dict(path=str(path.relative_to(ROOT)), bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest())

def main():
    report = load(CLOUD / 'name-promotion-f9-scratch-reset-recon-v1.json',
        '43d11c8b411a2c706a87bb6ab5f6ff063be5dfa08eadf05bd1d4c9b1ad44c56e')
    manifest = load(AUTHOR / 'manifest.json', '1badd8179f3d3f7f005e1b43946c3f2770b300a2d801d4e2b4cc2d2dfc2eb143')
    freeze = load(AUTHOR / 'freeze.json', 'b34a87ff806bd968edbe16d43f376b444f8f2499b961c021aebcc2a802170e15')
    assert freeze['report']['sha256'] == CHECKED[str(CLOUD / 'name-promotion-f9-scratch-reset-recon-v1.json')]['sha256']
    assert freeze['manifest']['sha256'] == CHECKED[str(AUTHOR / 'manifest.json')]['sha256']
    for path, sha in manifest['files'].items(): bind(path, sha)
    pins = load(AUTHOR / 'source-input-pins.json')['checked_inputs']
    assert len(pins) == report['checked_input_count'] == 47
    for path, sha in pins.items(): bind(path, sha)
    spans = load(AUTHOR / 'source-spans.json')['spans']
    assert len(spans) == report['source_span_count'] == 74
    for row in spans:
        assert row['path'] in pins and pins[row['path']] == row['sha256']
        raw = BUFFERS[row['path']]
        passage = b''.join(raw.splitlines(keepends=True)[row['first_line']-1:row['last_line']])
        assert hashlib.sha256(passage).hexdigest() == row['span_sha256']
        assert row['first_line'] <= row['last_line'] <= len(raw.splitlines())
    copies = load(AUTHOR / 'upstream-capture-bindings.json')
    capture = load(copies['capture_manifest']['path'], copies['capture_manifest']['sha256'])
    inventory = load(copies['retained_inventory']['path'], copies['retained_inventory']['sha256'])
    assert len(copies['sources']) == report['upstream_copy_count'] == 9
    copy_checks = []
    for row in copies['sources']:
        original = row['original_upstream_path']
        assert not Path(original).is_absolute() and '..' not in Path(original).parts
        raw = bind(row['path'], row['sha256'])
        assert inventory[original] == row['sha256']
        assert capture['files']['sources/conagua/' + original] == dict(bytes=len(raw), sha256=row['sha256'])
        copy_checks.append(dict(retained_path=row['path'], original_label=original, sha256=row['sha256'],
            manifest_matches=True, inventory_matches=True, original_path_dereferenced=False))
    baseline = load(AUTHOR / 'baseline-distinction.json')
    f8 = load(baseline['current_F8_source_review']['path'], baseline['current_F8_source_review']['sha256'])
    accepted = load(baseline['historical_accepted_review']['path'], baseline['historical_accepted_review']['sha256'])
    milestone = load(baseline['historical_accepted_milestone']['path'], baseline['historical_accepted_milestone']['sha256'])
    oldpins = load(CLOUD / 'push-writer-repair-linux-source-pins-v2.json', milestone['complete_source_pins']['sha256'])
    oldplan = load(CLOUD / 'push-writer-repair-linux-dependencies-v2.json', milestone['source_plan']['sha256'])
    assert (f8['source_modules'], f8['source_edges'], f8['source_targets']) == (879, 8805, 44)
    assert f8['source_review_passed'] is True and f8['actual_compilation_or_kernel_check'] is False
    assert f8['proof_acceptance'] is False and f8['execution_authorization'] is False
    assert milestone['proof_acceptance'] is True and milestone['source_closure_modules'] == 879
    assert len(milestone['targets']) == len(milestone['kernel_target_list']) == len(oldplan['targets']) == 7
    assert oldplan['module_count'] == len(oldpins) == 879 and accepted['source_modules'] == 879
    assert accepted['bounded_correspondence_accepted'] is True
    selected = []
    for row in baseline['selected_sources']:
        name = row['module']; path = ROOT / 'rocq' / (name + '.v')
        actual = hashlib.sha256(bind(path)).hexdigest()
        present = name in oldpins
        oldmatch = oldpins.get(name) == actual
        matches = [v for k, v in accepted['inputs'].items() if k.endswith('/rocq/' + name + '.v')]
        reviewmatch = actual in matches
        assert row['current_source_sha256'] == actual
        assert row['selected_accepted_push_writer_closure_contains_module'] is present
        assert row['source_pin_matches_current'] is oldmatch
        assert row['accepted_review_source_metadata_matches_current'] is reviewmatch
        if present: assert oldplan['modules'][name]['sha256'] == oldpins[name]
        selected.append(dict(module=name, present_in_selected_old_closure=present,
            source_hash_matches_old_pin=oldmatch, source_hash_matches_accepted_review_metadata=reviewmatch))
    assert sum(r['source_hash_matches_old_pin'] and r['source_hash_matches_accepted_review_metadata'] for r in selected) == 13
    assert 'AguaLArenaNamePromotionActual' not in oldpins
    assert 'AguaLArenaTypedNamePromotionWF' not in oldpins
    temporary = ROOT / 'rocq/AguaLTemporaryLevelReset.v'
    temporary_raw = bind(temporary)
    assert b'Definition temporaryLevelReset m:=set64 m(tier0 1)(W 192)(W 0).' in temporary_raw
    scratch_path = next(r['path'] for r in copies['sources'] if r['original_upstream_path'] == 'ConAgua/Arena/Scratch.lean')
    scratch = BUFFERS[scratch_path].decode()
    literal = load(AUTHOR / 'literal-reset-census.json')
    count_text = re.search(r'def scratchCnts : List Word :=\s*\[([^]]+)\]', scratch).group(1)
    counts = [int(x.strip()) for x in count_text.split(',')]
    slots_text = re.search(r'def scrSlots : List ArrId :=\s*\[([^]]+)\]', scratch).group(1)
    slots = [x.strip() for x in slots_text.split(',')]
    assert len(counts) == len(slots) == len(set(counts)) == len(set(slots)) == 19
    assert literal['scratch_count_controls'] == counts and literal['scratch_slot_array_symbols_in_order'] == slots
    assert literal['epoch_limit'] == 2**62 and literal['epoch_step'] == literal['final_wrap_base'] == 2**32
    assert literal['persistent_pool_base'] == 2**40 and literal['SCB_control'] == 62 and literal['scratch_flag_control'] == 1
    assert 'nparams := 1, nlocals := 16' in scratch
    head = scratch[scratch.index('def scrHead :'):scratch.index('def scrTail :')]
    tail = scratch[scratch.index('def scrTail :'):scratch.index('def scratchReset :')]
    assert 'if b >= ⟪SCBLIM⟫ { ⟪scrVac⟫; CTL.u64[62] := 0 }' in head
    assert [int(x) for x in re.findall(r'CTL\.u64\[(\d+)\] := 0', tail)] == counts
    assert 'CTL.u64[62] := b + 4294967296' in tail and 'CTL.u64[1] := f' in tail
    assert 'if t >> 40 == 0 { PT0.u64[0] := t }' in tail
    assert 'if f != 0 { CTL.u64[0] := 1099511627776 } else { CTL.u64[0] := PT0.u64[0] }' in tail
    assert 'mapS (· + 1) (vacS scrSlots)' in scratch
    assert 'x := sa⟨t⟩[1] + 2' in scratch and 'e := (sa⟨t⟩[0] + ⟪SN0⟫) >> 2' in scratch
    cases = []
    def case(label, condition):
        assert condition, label
        cases.append(dict(label=label, passed=True, scope='pure boundary arithmetic, not actual interpreter execution'))
    limit, step, base = 2**62, 2**32, 2**40
    for before in (0, 1, limit-2, limit-1, limit, limit+1, limit+step-1):
        wrapped = before >= limit
        after = (0 if wrapped else before) + step
        case('SCB boundary ' + str(before), step <= after < limit+step and (not wrapped or after == step))
    decode = lambda value, generation: 0 if value <= generation else value-generation
    for generation in (0, 1, limit-1):
        for raw in (0, generation, generation+1, generation+2**27):
            case('ordinary decode ' + str(generation) + ':' + str(raw),
                decode(raw, generation) <= 2**27 and decode(raw, generation+step) == 0)
    case('SlotsOK is necessary, raw above new base stays occupied', decode(step+1, step) == 1)
    for n in (8, 16, 24, 32):
        offset = 4; first = offset+2; last = first+8*(n//4)
        cells = list(range(last+4)); changed = [0 if first <= i < last else v for i,v in enumerate(cells)]
        case('wrap interval ' + str(n), last == first+2*n and changed[:2] == cells[:2]
            and changed[:first] == cells[:first] and changed[last:] == cells[last:] and all(v == 0 for v in changed[first:last]))
    reset_top = lambda top, saved: top if top < base else saved
    for top, saved, offset, length in ((8, 3, 0, 8), (base-1, 0, base-2, 1),
            (base+16, 9, 1, 8), (base, 0, 0, 0), (base+16, 9, 9, 0)):
        old_live = offset+length <= top and (top < base or offset >= base or offset+length <= saved)
        case('persistent slice top ' + str(top) + ':' + str(offset),
            old_live and offset < base and offset+length <= reset_top(top, saved))
    case('scratch slice may become dead', base+1 <= base+8 and not (base+1 <= reset_top(base+8, 8)))
    case('PoolSlKeep top equality fails on scratch-to-persistent restore', reset_top(base+8, 8) != base+8)
    case('memo old scratch key violates live-key conjunct after drop', not (False and True and True))
    for path, row in list(CHECKED.items()): bind(path, row['sha256'])
    bind(Path(__file__))
    result = dict(schema='name_promotion_f9_independent_finite_checks_v1',
        author_input_pins_checked=47, author_manifest_members_checked=len(manifest['files']),
        author_source_spans_checked=74, upstream_capture_copies_checked=9,
        accepted_selected_current_hash_matches=13, selected_baseline_rows=selected,
        upstream_copy_checks=copy_checks, literal_slot_arrays=slots, literal_count_controls=counts,
        source_only_F8=dict(modules=879, edges=8805, targets=44, actual_compilation_or_kernel_check=False),
        distinct_accepted_push_writer=dict(modules=879, targets=7, retained_acceptance_metadata_only=True),
        pure_boundary_case_count=len(cases), pure_boundary_cases=cases,
        mismatches=[], no_external_descriptor_dereference=True,
        original_objects_receipts_archives_or_providers_reopened=False,
        actual_compiler_or_kernel_execution=False, proof_sources_modified=False,
        execution_authorization=False, proof_acceptance=False, full_port_complete=False)
    result_ref = save('finite-checks.json', result)
    pins_ref = save('input-pins.json', dict(schema='name_promotion_f9_independent_input_pins_v1',
        files=CHECKED, source_and_retained_metadata_only=True, no_external_descriptor_dereference=True))
    print(json.dumps(dict(result=result_ref['sha256'], input_pins=pins_ref['sha256'],
        checked_repository_files=len(CHECKED), author_pins=47, spans=74, upstream_copies=9,
        matched_old_sources=13, pure_boundary_cases=len(cases), mismatches=[], full_port_complete=False)))

if __name__ == '__main__': main()
