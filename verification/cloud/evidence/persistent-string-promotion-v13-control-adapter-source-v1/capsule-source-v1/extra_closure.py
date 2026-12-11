"""Injected finite explicit source/control closure. No recursive descriptor walk."""


def explicit_descriptor(value):
    assert type(value)is dict and set(value)=={'path','sha256'}
    path,digest=value['path'],value['sha256']
    assert type(path)is str and 1<len(path)<=4096 and path.startswith('/')and '\x00'not in path and '\\'not in path
    q=Path(path);assert str(q)==path and '..'not in q.parts and all(p!='.env'and not p.endswith('.env')for p in q.parts)
    assert type(digest)is str and len(digest)==64 and all(c in '0123456789abcdef'for c in digest)
    assert path.startswith(str(R)+'/')or path.startswith('/workspace/.proof-native/')or path.startswith('/workspace/.proof-linux/')or(path=='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'and digest=='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7')
    assert not any(path==v or path.startswith(v+'/')for v in EXPLICIT_FORBIDDEN)
    return path,digest


def explicit_review_json(raw):
    def pairs(items):
        value={}
        for key,item in items:
            assert key not in value
            value[key]=item
        return value
    def number(text):
        value=float(text)
        assert value==value and value not in(float('inf'),-float('inf'))
        return value
    def constant(text):
        raise ValueError('finite JSON review')
    return json.loads(raw,object_pairs_hook=pairs,parse_float=number,parse_constant=constant)


def include_explicit_controls():
    prior=dict(pins)
    for descriptor in EXPLICIT_CONTROL_REFS:
        path,digest=explicit_descriptor(descriptor)
        assert path.startswith(str(C)+'/')
        read(path,digest)
    for authority in EXPLICIT_REVIEW_MAPS:
        assert type(authority)is dict and set(authority)=={'role','descriptor','field','required_pass_field','declared_count'}
        assert authority['field']=='checked_files'and authority['required_pass_field']in('source_review_passed','fragment_contract_review_passed')
        count=authority['declared_count'];assert type(count)is int and 0<count<=16384
        path,digest=explicit_descriptor(authority['descriptor'])
        assert path.startswith(str(C)+'/')
        review=explicit_review_json(read(path,digest))
        assert type(review)is dict and review.get(authority['required_pass_field'])is True
        assert review.get('blocking_findings',[])==[]and review.get('execution_authorization',False)is False
        assert review.get('proof_acceptance')is False and review.get('full_port_complete')is False
        addition=review['checked_files'];assert type(addition)is dict and len(addition)==count
        for path,digest in addition.items():
            explicit_descriptor({'path':path,'sha256':digest});add(path,digest)
    assert all(pins.get(path)==digest for path,digest in prior.items())


def validate_expanded_closure():
    assert prepared['schema']=='persistent_string_promotion_v13_boundary_preparation_v1'
    history=prepared['history_ref'];path,digest=explicit_descriptor(history)
    assert path not in binding['input_refs']
    assert prepared['complete_input_refs']=={**binding['input_refs'],path:digest}
    assert all(pins.get(path)==digest for path,digest in prepared['complete_input_refs'].items())
    for path,digest in pins.items():explicit_descriptor({'path':path,'sha256':digest})
    assert len(pins)<=16382
