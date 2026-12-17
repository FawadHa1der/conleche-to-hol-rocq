"""Reconstruct all result fields in the source-only correspondence review."""
import json

from shapes import C, HERE, UNITS, additional, analyze, getunit, registry, require, sha, type0


def verify():
    sources = {unit: getunit(unit) for unit in UNITS}
    parent = C / 'evidence/hol-rows-716-1001-v3'
    review = (parent / 'component-review.json').read_bytes()
    require(sha(review) == '7c65f46546b11ea182351808c12226f5d049b2152b6363e2acd790f04e0f73a9',
            'previous review')
    prior = json.loads(review)
    check = parent / 'checked-replay.json'
    require(sha(check.read_bytes()) == prior['review_sha256'], 'previous reconstruction')
    report = dict(analyze(sources), source_only=True, proof_acceptance=False,
                  full_port_complete=False, native_execution=False,
                  paper_projection_origin=str(check.relative_to(C.parents[1])),
                  decoder_runtime_log_sha256=prior['runtime_log_sha256'],
                  decoder_signature_sha256=sha(registry),
                  decoder_constant_count=len(type0['constants']),
                  modeled_additional_schemes=additional(),
                  unit_hashes={unit: sha(text) for unit, text in sources.items()},
                  additional_map_sha256=sha((HERE / 'draft-source-map.json').read_bytes()))
    expected = json.loads((HERE / 'static-review.json').read_bytes())
    require(report.keys() == expected.keys(), 'report keys')
    for k, value in report.items():
        require(json.dumps(value, sort_keys=True) == json.dumps(expected[k], sort_keys=True), k)
    print(len(report), 'fields reconstructed from sources, modeled schemes and the pinned type projection')
    print(len(report['exports']), 'statements and', report['arguments'], 'specialization arguments')
    print('source_only=true proof_acceptance=false full_port_complete=false')


if __name__ == '__main__':
    verify()
