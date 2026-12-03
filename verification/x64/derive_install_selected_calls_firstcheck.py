from pathlib import Path
import ast,hashlib,difflib
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port');N=R.parent/'.proof-native';oldp=Path('/tmp/x64-install-selection-native-firstcheck.py');out=Path('/tmp/x64-install-selected-calls-native-firstcheck.py')
def sha(p):
 with p.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
assert sha(oldp)=='928345f9e9a9de88b313d0f37033e9a41ef222b645cad6b1ce128b255c2fc47c'
old=oldp.read_text();s=old
s=s.replace("BUILD = NATIVE / 'x64-install-selection-work'","BUILD = NATIVE / 'x64-install-selected-calls-work'")
s=s.replace("GENERATED = NATIVE / 'x64-install-selection-generated'","GENERATED = NATIVE / 'x64-install-selected-calls-generated'")
s=s.replace("LOGS = NATIVE / 'x64-install-selection-firstchecks'","LOGS = NATIVE / 'x64-install-selected-calls-firstchecks'")
s=s.replace("PRIOR = ROOT / 'verification/x64/checker-install-pins-checkpoint.json'","PRIOR = ROOT / 'verification/x64/checker-install-selection-checkpoint.json'")
s=s.replace("IMPORTS = Path('/tmp/x64-install-selection-main4418-import-proposal.json')\nIMPORT_REVIEW = Path('/tmp/x64-install-selection-main4418-root-import-review.json')\nIMPORT_COPY = Path('/tmp/x64-install-selection-main4418-copy-receipt.json')\n",'')
s=s.replace("IMPORT_OBJECTS = NATIVE / 'x64-install-selection-main4418-imports'", "IMPORT_OBJECTS = NATIVE / 'x64-install-selection-main4418-imports'\nSELECTION_OBJECTS = NATIVE / 'x64-install-selection5498'")
mods=['AguaLInstallStepGoCode','AguaLInstallActions','AguaLInstallResultShape','AguaLInstallStepGoEntry','AguaCheckerInstallStepGoEntry','AguaLInstallSelectedCall','AguaLCheckerInstallDispatchEntryMeaning','AguaLCheckerInstallSelectedCalls']
s=s.replace("MODULES = ['AguaLInstallSourceSelection']",'MODULES = '+repr(mods))
a=s.index('def verify():');b=s.index('\ndef configuration(',a)
s=s[:a]+'''def verify():
    assert sha(PRIOR) == '941c54611326c7fb3a3d2146a92e18106be0786ebc872d4f0658130cd7a709d6'
    prior = json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and prior['audit']['exit_code'] == 0
    assert prior['audit']['all_four_assumption_categories_empty']
    assert prior['audit']['resource_stop'] is None and prior['audit']['monitor_error'] is None
    pairs = {**prior['dependencies'], **prior['targets']}
    assert len(pairs) == 5498
    assert len(prior['canonical_object_stores']) == 3
    assert prior['native_checked_object_roots'] == [str(PRIOR_OBJECTS),str(IMPORT_OBJECTS),str(SELECTION_OBJECTS)]
    seen = set()
    for store, directory, count in zip(prior['canonical_object_stores'], [PRIOR_OBJECTS,IMPORT_OBJECTS,SELECTION_OBJECTS], [5377,120,1]):
        assert store['directory'] == str(directory) and len(store['pairs']) == count
        assert not seen.intersection(store['pairs'])
        seen.update(store['pairs'])
        assert {p.stem for p in directory.glob('*.vo')} == set(store['pairs'])
        for name, pair in store['pairs'].items():
            assert pair == pairs[name]
            for suffix, key in [('.v','source_sha256'),('.vo','object_sha256')]:
                assert sha(directory / (name + suffix)) == pair[key], (name,suffix)
    assert seen == set(pairs) and not set(MODULES).intersection(pairs)
    assert BUILD.is_dir() and {p.stem for p in BUILD.glob('*.vo')} <= set(MODULES)
    for name, expected in {**prior['files'], **prior['supplemental_files']}.items():
        assert sha(ROOT / name) == expected, name
    provenance = json.loads(PROVENANCE.read_text())
    assert len(provenance['native_artifact_sha256']) == 3705
    for name, expected in provenance['native_artifact_sha256'].items():
        assert sha(Path(name)) == expected, name
    prefix = '/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/'
    assert len(prior['installed_library_inventory']) == 703
    for path, expected in prior['installed_library_inventory'].items():
        assert path.startswith(prefix)
        assert sha(NATIVE / 'linux-coqlib' / path[len(prefix):]) == expected, path
    return prior, provenance
''' +s[b:]
oldmap="'-R', str(PRIOR_OBJECTS), 'ConLeche', '-R', str(IMPORT_OBJECTS), 'ConLeche', '-R', '.', 'ConLeche'"
newmap="'-R', str(PRIOR_OBJECTS), 'ConLeche', '-R', str(IMPORT_OBJECTS), 'ConLeche', '-R', str(SELECTION_OBJECTS), 'ConLeche', '-R', '.', 'ConLeche'"
assert s.count(oldmap)==1;s=s.replace(oldmap,newmap)
s=s.replace("'prior_pairs': 5377", "'prior_pairs': 5498")
s=s.replace("                     'imported_main4418_pairs': 120, 'import_proposal_sha256': sha(IMPORTS),\n                     'imported_modules': json.loads(IMPORTS.read_text())['new_imported_modules'],\n                     'import_object_directory': str(IMPORT_OBJECTS),\n", "                     'additional_imports': 0, 'prior_object_stores': [{'directory':store['directory'],'pair_count':len(store['pairs'])} for store in prior['canonical_object_stores']],\n")
assert not out.exists();out.write_text(s)
of={n.name:n for n in ast.parse(old).body if isinstance(n,ast.FunctionDef)};nf={n.name:n for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
for n in ['sha','memory','preserve_prelaunch_observation','configuration','source']:assert ast.dump(of[n])==ast.dump(nf[n]),n
assert ast.get_source_segment(s,nf['check'])==ast.get_source_segment(old,of['check']).replace(oldmap,newmap)
work=N/'x64-install-selected-calls-work';assert not work.exists();work.mkdir()
p=Path('/tmp/x64-install-selected-calls-firstcheck-driver.diff');assert not p.exists();p.write_text(''.join(difflib.unified_diff(old.splitlines(True),s.splitlines(True),fromfile=str(oldp),tofile=str(out))))
print(out,sha(out),p,sha(p))
