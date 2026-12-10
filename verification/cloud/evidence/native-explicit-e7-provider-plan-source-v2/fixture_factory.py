"""Full-cardinality SYNTHETIC fixture factory. No bytes are compiled artifacts."""
import hashlib


def make_fixture(frontier, authorities):
    roots = ['/__SYNTHETIC_E7__/early', '/__SYNTHETIC_E7__/later']
    interval = 'c' * 64
    imported = {row['module']: row for row in frontier['companions']}
    packages = sorted({name.split('.')[0] for name in imported})
    candidates = []
    for package in packages:
        candidates.append({'package': [package], 'observations': [
            {'searchRoot': root, 'packageDirectoryPath': root + '/' + package,
             'rootOleanPath': root + '/' + package + '.olean', 'packageDirectoryPresent': True,
             'rootOleanPresent': False, 'intervalId': interval} for root in roots]})
    rows, blobs = [], {}
    inode = 1
    for name in sorted(imported):
        source = frontier['nodes'][name]
        components = name.split('.')
        olean = roots[0] + '/' + '/'.join(components) + '.olean'
        stem = olean[:-len('.olean')]
        expected_imports = [{'module': imp['name'].split('.'), 'isExported': imp['exported'],
                             'isMeta': imp['meta'], 'importAll': imp['all']} for imp in source['ordered_imports']]
        groups = []
        for role_names in [('olean', 'olean.server', 'olean.private'), ('ir.sig', 'ir')]:
            parts, prior = [], []
            for role in role_names:
                identifier = name + '#' + role
                raw = ('SYNTHETIC-NOT-COMPACTED:' + identifier).encode()
                blobs[identifier] = raw
                digest = hashlib.sha256(raw).hexdigest()
                identity = {'dev': 17, 'ino': inode, 'mode': 0o100644, 'nlink': 1,
                            'size': len(raw), 'mtimeNs': 1, 'ctimeNs': 1}
                inode += 1
                path = (olean if role == 'olean' else olean + '.' + role.removeprefix('olean.')) if role.startswith('olean') else stem + '.' + role
                header = {'isModule': True, 'imports': [dict(imp, module=list(imp['module'])) for imp in expected_imports]} if role.startswith('olean') else (
                    {'isModule': False, 'imports': []} if role == 'ir.sig' else None)
                parts.append({'role': role, 'path': path, 'canonicalPath': path, 'blobId': identifier,
                              'byteCount': len(raw), 'sha256': digest, 'rereadSha256': digest,
                              'identityBefore': dict(identity), 'identityOpen': dict(identity), 'identityAfter': dict(identity),
                              'priorRegions': list(prior), 'header': header, 'intervalId': interval})
                prior.append(identifier)
            groups.append(parts)
        rows.append({'module': components, 'sourceSha256': source['source_sha256'],
                     'E3E6IRProducer': imported[name]['E3_E6_IR_producer'],
                     'requirements': {'hasData': True, 'importAll': True, 'needsIR': True, 'irPhases': 'all',
                                      'needsIRTrans': source['needsIRTrans']},
                     'selectedProviderRoot': roots[0], 'selectedOleanPath': olean,
                     'oleanParts': groups[0], 'irParts': groups[1]})
    plan = {'schema': 'native_explicit_e7_provider_plan_v1',
            'sourceFrontierSha256': authorities['frontier'], 'rootDesignSha256': authorities['root'],
            'cacheClarificationSha256': authorities['cache'], 'rootAliasSha256': frontier['alias_sha256'],
            'counts': {'modules': 2960, 'roleBindings': 14800, 'sourceEdges': 14263,
                       'packages': len(packages), 'searchRoots': len(roots), 'totalBlobBytes': sum(map(len, blobs.values()))},
            'route': {'setupOverride': None, 'importArtifactMap': [], 'rootImportLevel': 'private',
                      'rootIsModule': False, 'loadIRSig': False, 'orderedSearchPath': roots,
                      'intervalId': interval, 'cache': {'initialEntries': [], 'initiallyEmptyClaim': True,
                      'searchPathUnchangedClaim': True, 'prefixFilesystemStableClaim': True, 'onlyFindOLeanUpdatesClaim': True}},
            'packageCandidates': candidates, 'modules': rows,
            'supplierClaims': {'actualProviderAuthenticated': False, 'compiledCorrespondenceComplete': False,
                               'runtimeAccepted': False, 'proofAccepted': False, 'freshProcess': False}}
    return plan, blobs
