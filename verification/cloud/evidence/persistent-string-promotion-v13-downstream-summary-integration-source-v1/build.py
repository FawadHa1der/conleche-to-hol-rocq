"""Pure HELD source transformer. No file writes or operational entrypoint.

The caller supplies exact reviewed source bytes and resolved source-only bindings.
This function returns held bytes; placement, root review and actual use are separate.
"""
import ast
import copy
import hashlib
import re
from pathlib import PurePosixPath

R = '/workspace/conleche-to-hol-rocq'
E = R + '/verification/cloud/evidence'
C = R + '/verification/cloud'
SUMMARY_SOURCE = {'path': E + '/persistent-string-promotion-historical-representation-summary-source-v1/summary_contract.py',
                  'sha256': '016d30d8b3769ffb3e23ef0d97faa4b4f91880ac1a1aa70bbd5a6944fae68277'}
POLICY = {'path': E + '/persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json',
          'sha256': 'de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'}
COMPONENT_SHA = {
    'compact_builder': '31b8e8ab6e5ac4ecf6a88bb9f3c25fdbd43395d33cb566b7151ca97b8a0e387d',
    'compact_fragment': 'fbe5fc8b5773b8f89df1565cdc5199b3713ad966f3879eb7805bbda7e77d1962',
    'retained_summary': '4784802536acbf98ab0a3fce054a835c1252b68306ef322733dbf4a7ca08dc69',
    'integration_fragments': '98e7307e50b11235c4c1f60459f13c85f519dc715ff362f4a6eecaec1b8dd51e',
}
PATH_SLOTS = {
    'capture': ('SELF', 'ATTEMPT', 'DEST', 'REQUEST', 'RUNNER_REVIEW', 'BINDING'),
    'boundary': ('HERE', 'SELF', 'CAPSULE', 'ROOT_REVIEW', 'OUT', 'REPORT', 'GATE', 'ROOT_PREPARATION_ACCEPTANCE'),
    'writer': ('SELF', 'ATTEMPT', 'REQUEST', 'ROOT_REVIEW', 'CAPSULE', 'REPORT', 'PREPARATION_ACCEPTANCE',
               'BOUNDARY_ACCEPTANCE', 'BOUNDARY_COLLECTION', 'DEST'),
}
DEPENDENCIES = ('materializer', 'materializer_root_review', 'materializer_peer_review',
                'summary_root_review', 'summary_peer_review', 'physical_selection')
ROLE_METHOD = {'capture': 'full_prepare', 'boundary': 'replay_preparation', 'writer': 'compare_prepared'}
SOURCE_RETARGETS = ('builder', 'collector', 'scan_template', 'preparation', 'preparation_template',
                    'preparation_contract', 'preparation_acceptance_contract')
NEW_NAMES = {'historical_summary_api', 'historical_summary_sizes', 'validate_materialized_summary',
             'HISTORICAL_SUMMARY_SOURCE', 'HISTORICAL_SUMMARY_POLICY'}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def descriptor(value):
    need(type(value) is dict and set(value) == {'path', 'sha256'}, 'exact resolved source descriptor')
    path(value['path'])
    need(type(value['sha256']) is str and re.fullmatch('[0-9a-f]{64}', value['sha256']) is not None,
         'resolved exact source SHA256')
    return value


def path(value):
    need(type(value) is str and value.startswith(C + '/') and '\x00' not in value and '\\' not in value
         and str(PurePosixPath(value)) == value and '..' not in PurePosixPath(value).parts,
         'canonical task source/output path')
    return value


def pending_parameters():
    return {'schema': 'promotion_v13_downstream_summary_source_parameters_v1',
        'held_source_only': True, 'execution_authorization': False,
        'proof_acceptance': False, 'full_port_complete': False,
        'dependencies': {name: None for name in DEPENDENCIES},
        'physical_selection_count': None, 'physical_selection_bytes': None,
        'paths': {role: {name: None for name in names} for role, names in PATH_SLOTS.items()},
        'boundary_sources': {name: None for name in SOURCE_RETARGETS},
        'boundary_additional_controls': None, 'boundary_reviewer': None}


def validate_parameters(parameters, role):
    expected = pending_parameters()
    need(type(parameters) is dict and set(parameters) == set(expected), 'closed source parameter schema')
    need(parameters['schema'] == expected['schema'] and parameters['held_source_only'] is True and
         all(parameters[k] is False for k in ('execution_authorization', 'proof_acceptance', 'full_port_complete')),
         'held source parameters have no runtime authority')
    deps = parameters['dependencies']
    need(type(deps) is dict and set(deps) == set(DEPENDENCIES), 'complete dependency slots')
    for value in deps.values():
        descriptor(value)
    need(type(parameters['paths']) is dict and set(parameters['paths']) == set(PATH_SLOTS), 'exact three roles')
    for selected_role, names in PATH_SLOTS.items():
        values = parameters['paths'][selected_role]
        need(type(values) is dict and set(values) == set(names), 'exact role path slots')
        for value in values.values():
            if selected_role == role or value is not None:
                path(value)
    sources = parameters['boundary_sources']
    need(type(sources) is dict and set(sources) == set(SOURCE_RETARGETS), 'exact boundary dependency retargets')
    for value in sources.values():
        if role == 'boundary' or value is not None:
            descriptor(value)
    controls = parameters['boundary_additional_controls']
    if role == 'boundary' or controls is not None:
        need(type(controls) is dict and 0 < len(controls) <= 16384, 'resolved finite extra control closure')
        for p, h in controls.items():
            descriptor({'path': p, 'sha256': h})
        for name in DEPENDENCIES:
            d = deps[name]
            need(controls.get(d['path']) == d['sha256'], 'complete dependency control pin ' + name)
    if role == 'boundary':
        need(sources['builder'] == deps['materializer'], 'same concrete MAT8 for all roles')
        need(sources['preparation']['path'] == parameters['paths']['capture']['SELF'], 'exact future capture source path')
        need(type(parameters['boundary_reviewer']) is str and 1 <= len(parameters['boundary_reviewer']) <= 100,
             'resolved reviewer name')
    count, total = parameters['physical_selection_count'], parameters['physical_selection_bytes']
    need(type(count) is int and 0 < count < 16384 and type(total) is int and 0 <= total <= 2**31,
         'resolved selection census with generated history slot reserved')
    p = parameters['paths']
    for a, b, label in ((p['capture']['DEST'], p['writer']['DEST'], 'preparation/writer destination'),
                        (p['boundary']['CAPSULE'], p['writer']['CAPSULE'], 'capsule'),
                        (p['boundary']['REPORT'], p['writer']['REPORT'], 'report'),
                        (p['boundary']['ROOT_PREPARATION_ACCEPTANCE'], p['writer']['PREPARATION_ACCEPTANCE'], 'preparation acceptance')):
        if a is not None and b is not None:
            need(a == b, 'same ' + label)
    if p['boundary']['GATE'] is not None and p['writer']['DEST'] is not None:
        need(p['boundary']['GATE'] == p['writer']['DEST'] + '/root-one-shot-gate.json', 'same gate path')
    if role == 'capture':
        need(p['capture']['BINDING'] == deps['physical_selection']['path'], 'exact selected binding path')
    if role == 'boundary':
        need(p['boundary']['SELF'] == p['boundary']['HERE'] + '/review.py', 'boundary source path')
        need(p['boundary']['REPORT'] == p['boundary']['OUT'] + '/independent-final-boundary-review.json', 'boundary report path')
    return parameters


def _definitions(text):
    return {n.name: n for n in ast.parse(text).body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}


def _replace_segment(text, node, replacement):
    lines = text.splitlines(keepends=True)
    offsets = [0]
    for line in lines:
        offsets.append(offsets[-1] + len(line))
    a = offsets[node.lineno - 1] + node.col_offset
    b = offsets[node.end_lineno - 1] + node.end_col_offset
    return text[:a] + replacement + text[b:]


def _replace_once(text, old, new):
    need(text.count(old) == 1, 'exact one reviewed callsite/statement')
    return text.replace(old, new, 1)


def _assignment_nodes(text):
    nodes = {}
    for n in ast.parse(text).body:
        if isinstance(n, ast.Assign):
            for target in n.targets:
                if isinstance(target, ast.Name):
                    need(target.id not in nodes, 'unique module assignment')
                    nodes[target.id] = n
    return nodes


def _assigned(text, name, value_source):
    node = _assignment_nodes(text)[name]
    return _replace_segment(text, node.value, value_source)


def _literal_path(node):
    need(isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == 'Path'
         and len(node.args) == 1 and not node.keywords, 'literal baseline Path')
    return ast.literal_eval(node.args[0])


def _render(role, baseline, compact_builder, compact_fragment, retained_summary, integration_fragments, parameters):
    """Private pure transform; public build_role authenticates parameters/inputs."""
    scope = {'__name__': '_held_compact_source_transform', '__file__': E + '/persistent-string-promotion-targeted-compact-metadata-source-v1/build.py'}
    exec(compile(compact_builder, scope['__file__'], 'exec'), scope)
    compact, compact_record = scope['transform'](role, baseline, compact_fragment)
    before = compact.decode()
    shared = retained_summary.decode()
    fragments = integration_fragments.decode()
    methods = _definitions(fragments)
    text = _replace_segment(before, _definitions(before)[ROLE_METHOD[role]],
                            ast.get_source_segment(fragments, methods[ROLE_METHOD[role]]))
    if role in ('capture', 'writer'):
        fields = ast.literal_eval(_assignment_nodes(text)['PREPARATION_FIELDS'].value)
        need('historical_representation' not in fields.split(), 'new preparation field absent')
        text = _assigned(text, 'PREPARATION_FIELDS', repr(fields + ' historical_representation'))
    if role == 'writer':
        text = _replace_once(text, "materialized=module['materialize'](expanded,buffers,issuance);outcome['full_production_materialize_returned']=True",
            "materialized=module['materialize'](expanded,buffers,issuance,prepared_context=returned);outcome['full_production_materialize_returned']=True\n        validate_materialized_summary(materialized,pins,buffers)")
    functions = [ast.get_source_segment(shared, n) for n in ast.parse(shared).body if isinstance(n, ast.FunctionDef)]
    if role == 'writer':
        functions.append(ast.get_source_segment(fragments, methods['validate_materialized_summary']))
    config = 'HISTORICAL_SUMMARY_SOURCE = ' + repr(SUMMARY_SOURCE) + '\nHISTORICAL_SUMMARY_POLICY = ' + repr(POLICY) + '\n\n'
    insertion = ast.get_source_segment(text, _definitions(text)['main'])
    text = _replace_once(text, insertion, config + '\n\n'.join(functions) + '\n\n' + insertion)
    assignments = _assignment_nodes(text)
    settings = parameters['paths'][role]
    for name, value in settings.items():
        # Refuse an inherited output/source destination: all are fresh root choices.
        if isinstance(assignments[name].value, ast.Call):
            need(value != _literal_path(assignments[name].value), 'fresh role path ' + name)
        text = _assigned(text, name, 'Path(' + repr(value) + ')')
    deps = parameters['dependencies']
    changed_globals = set(settings)
    if role in ('capture', 'writer'):
        for name, value in (('MATERIALIZER', deps['materializer']), ('MATERIALIZER_REVIEW', deps['materializer_root_review'])):
            text = _assigned(text, name, 'Path(' + repr(value['path']) + ')')
            text = _assigned(text, name + '_SHA', repr(value['sha256']))
            changed_globals.update((name, name + '_SHA'))
        old_required = "str(MATERIALIZER_REVIEW):MATERIALIZER_REVIEW_SHA},'" + ('capture runner' if role == 'capture' else 'gate writer') + "')"
        new_required = "str(MATERIALIZER_REVIEW):MATERIALIZER_REVIEW_SHA,HISTORICAL_SUMMARY_SOURCE['path']:HISTORICAL_SUMMARY_SOURCE['sha256'],HISTORICAL_SUMMARY_POLICY['path']:HISTORICAL_SUMMARY_POLICY['sha256']},'" + ('capture runner' if role == 'capture' else 'gate writer') + "')"
        text = _replace_once(text, old_required, new_required)
        changed_globals.add('PREPARATION_FIELDS')
        if role == 'capture':
            for name, value in (('BINDING_SHA', deps['physical_selection']['sha256']),
                                ('EXPECTED_FILES', parameters['physical_selection_count']),
                                ('EXPECTED_BYTES', parameters['physical_selection_bytes'])):
                text = _assigned(text, name, repr(value)); changed_globals.add(name)
    else:
        old_sources = ast.literal_eval(ast.unparse(_assignment_nodes(text)['SOURCES'].value).replace('Path(', '('))
        sources = {k: {'path': v[0], 'sha256': v[1]} for k, v in old_sources.items()}
        sources.update(parameters['boundary_sources'])
        sources.update(summary_contract=SUMMARY_SOURCE, summary_policy=POLICY)
        rendered = '{' + ',\n'.join(repr(k) + ':(Path(' + repr(v['path']) + '),' + repr(v['sha256']) + ')' for k, v in sources.items()) + '}'
        text = _assigned(text, 'SOURCES', rendered)
        controls = ast.literal_eval(_assignment_nodes(text)['REQUIRED_CONTROL_PINS'].value)
        for p, h in parameters['boundary_additional_controls'].items():
            need(p not in controls or controls[p] == h, 'old control pins cannot change')
            controls[p] = h
        text = _assigned(text, 'REQUIRED_CONTROL_PINS', repr(controls))
        text = _assigned(text, 'REVIEWER', repr(parameters['boundary_reviewer']))
        changed_globals.update(('SOURCES', 'REQUIRED_CONTROL_PINS', 'REVIEWER'))
    # Compact allowlist follows the chosen fresh output root, retaining exact names.
    if role != 'boundary':
        names = ('input-inventory.json', 'declared-input-refs.json', 'checked-input-refs.json')
        text = _assigned(text, 'COMPACT_METADATA_ARGUMENTS', 'frozenset(' + repr(tuple(settings['ATTEMPT'] + '/' + n for n in names)) + ')')
        changed_globals.add('COMPACT_METADATA_ARGUMENTS')
    old_defs, new_defs = _definitions(before), _definitions(text)
    changed_defs = {ROLE_METHOD[role], 'main'}
    added_defs = set(new_defs) - set(old_defs)
    need(added_defs == ({'historical_summary_api', 'historical_summary_sizes'} |
                       ({'validate_materialized_summary'} if role == 'writer' else set())), 'exact new definitions')
    for name, node in old_defs.items():
        if name not in changed_defs:
            need(ast.get_source_segment(before, node) == ast.get_source_segment(text, new_defs[name]),
                 'conserved inherited definition ' + name)
    need(ast.get_source_segment(text, new_defs[ROLE_METHOD[role]]) ==
         ast.get_source_segment(fragments, methods[ROLE_METHOD[role]]), 'exact integrated comparison fragment')
    # Normalize only the enumerated main callsite deltas, not the entire main.
    main_check = copy.deepcopy(new_defs['main'])
    removed_source_pins = 0
    for node in ast.walk(main_check):
        if isinstance(node, ast.Dict):
            keep = []
            for i, key in enumerate(node.keys):
                if (isinstance(key, ast.Subscript) and isinstance(key.value, ast.Name) and
                        key.value.id in ('HISTORICAL_SUMMARY_SOURCE', 'HISTORICAL_SUMMARY_POLICY')):
                    need(isinstance(key.slice, ast.Constant) and key.slice.value == 'path', 'exact new source-pin key')
                    val = node.values[i]
                    need(isinstance(val, ast.Subscript) and isinstance(val.value, ast.Name) and
                         val.value.id == key.value.id and isinstance(val.slice, ast.Constant) and
                         val.slice.value == 'sha256', 'exact new source-pin digest')
                    removed_source_pins += 1
                else:
                    keep.append(i)
            node.keys = [node.keys[i] for i in keep]
            node.values = [node.values[i] for i in keep]
    need(removed_source_pins == (2 if role in ('capture', 'writer') else 0), 'only exact new root source requirements')
    if role == 'writer':
        materialize_calls = [n for n in ast.walk(main_check) if isinstance(n, ast.Call) and
            isinstance(n.func, ast.Subscript) and isinstance(n.func.value, ast.Name) and
            n.func.value.id == 'module' and isinstance(n.func.slice, ast.Constant) and n.func.slice.value == 'materialize']
        need(len(materialize_calls) == 1 and len(materialize_calls[0].keywords) == 1 and
             materialize_calls[0].keywords[0].arg == 'prepared_context' and
             isinstance(materialize_calls[0].keywords[0].value, ast.Name) and
             materialize_calls[0].keywords[0].value.id == 'returned', 'same exact prepared tuple argument')
        materialize_calls[0].keywords = []
        removed_calls = []
        class RemoveMaterializedCheck(ast.NodeTransformer):
            def visit_Expr(self, node):
                if isinstance(node.value, ast.Call) and isinstance(node.value.func, ast.Name) and node.value.func.id == 'validate_materialized_summary':
                    need(ast.dump(node.value, include_attributes=False) == ast.dump(ast.parse('validate_materialized_summary(materialized,pins,buffers)').body[0].value, include_attributes=False), 'exact nested-summary check arguments')
                    removed_calls.append(node)
                    return None
                return self.generic_visit(node)
        main_check = RemoveMaterializedCheck().visit(main_check)
        need(len(removed_calls) == 1, 'exactly one nested materialization summary check')
    need(ast.dump(main_check, include_attributes=False) == ast.dump(old_defs['main'], include_attributes=False),
         'all other main statements unchanged')
    normalized = ast.parse(text)
    old_tree = ast.parse(before)
    old_assign = _assignment_nodes(before)
    normalized.body = [n for n in normalized.body if not
        ((isinstance(n, ast.FunctionDef) and n.name in added_defs) or
         (isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id in NEW_NAMES for t in n.targets)))]
    for i, node in enumerate(normalized.body):
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)) and node.name in changed_defs:
            normalized.body[i] = copy.deepcopy(old_defs[node.name])
        if isinstance(node, ast.Assign):
            names = [t.id for t in node.targets if isinstance(t, ast.Name)]
            if len(names) == 1 and names[0] in changed_globals:
                node.value = copy.deepcopy(old_assign[names[0]].value)
    need(ast.dump(normalized, include_attributes=False) == ast.dump(old_tree, include_attributes=False),
         'all other module AST conserved')
    return text.encode(), {'role': role, 'compact': compact_record,
        'changed_definitions': sorted(changed_defs), 'added_definitions': sorted(added_defs),
        'changed_assignments': sorted(changed_globals), 'other_inherited_definitions_byte_identical': True,
        'remaining_AST_unchanged': True, 'provider_calls_added': False,
        'held_source_only': True, 'operational_paths_written': False,
        'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}


def build_role(role, baseline, components, parameters):
    """Return held candidate bytes; reject unresolved final descriptors before generation."""
    need(type(role) is str and role in PATH_SLOTS, 'closed consumer role')
    validate_parameters(parameters, role)
    need(type(components) is dict and set(components) == set(COMPONENT_SHA), 'exact source component set')
    for name, expected in COMPONENT_SHA.items():
        need(type(components[name]) is bytes and digest(components[name]) == expected, 'exact source component ' + name)
    return _render(role, baseline, components['compact_builder'], components['compact_fragment'],
                   components['retained_summary'], components['integration_fragments'], parameters)
