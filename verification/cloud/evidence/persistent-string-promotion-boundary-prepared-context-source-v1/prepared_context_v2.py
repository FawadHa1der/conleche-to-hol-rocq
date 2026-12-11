"""Pure MAT integration fragment; names are supplied by the reviewed materializer.

The fragment cannot prepare evidence, construct an owner or read a physical file.
Its seal is for the exact seven-tuple produced by one invocation of prepare.
Reviewed callers pass that retained tuple directly to materialize.
"""

def seal_prepared_context(binding, buffers, returned):
    require(type(returned) is tuple and len(returned) == 7, 'exact preparation tuple')
    result, memory, checked, legacy, plan, base, previous = returned
    require(type(memory) is Memory, 'exact prepared Memory type')
    require(not hasattr(memory, '_prepared_context'), 'preparation context cannot be resealed')
    require(type(binding) is dict and type(buffers) is dict, 'exact binding and supplied buffers')
    require(set(binding['input_refs']) == set(buffers), 'original supplied map keys')
    require(result['complete_input_refs'] == memory.pins, 'prepared physical map')
    for path, sha in binding['input_refs'].items():
        require(memory.pins.get(path) == sha and memory.buffers.get(path) is buffers[path],
                'prepared original byte object differs: ' + path)
    prepared_snapshot(memory)
    memory._prepared_context_byte_objects = tuple(sorted(memory.buffers.items()))
    memory._prepared_context_binding = binding
    memory._prepared_context_buffers = buffers
    memory._prepared_context_binding_digest = digest(encode(binding))
    memory._prepared_context_result_digest = digest(encode(result))
    memory._prepared_context = returned
    return returned


def reuse_prepared_context(binding, buffers, returned):
    require(type(returned) is tuple and len(returned) == 7, 'exact retained preparation tuple')
    result, memory, checked, legacy, plan, base, previous = returned
    require(type(memory) is Memory and getattr(memory, '_prepared_context', None) is returned,
            'only the original sealed preparation tuple may be reused')
    require(memory._prepared_context_binding is binding and memory._prepared_context_buffers is buffers,
            'retained preparation belongs to another binding or buffer map')
    require(digest(encode(binding)) == memory._prepared_context_binding_digest,
            'root binding changed after preparation')
    require(digest(encode(result)) == memory._prepared_context_result_digest,
            'preparation result changed after preparation')
    require(type(binding['input_refs']) is dict and set(binding['input_refs']) == set(buffers),
            'original supplied input set changed')
    require(result['complete_input_refs'] == memory.pins and set(memory.pins) == set(memory.buffers),
            'complete prepared physical map changed')
    require(set(memory.pins) == set(binding['input_refs']) | {result['history_ref']['path']},
            'only exact generated history may extend the original input map')
    for path, sha in binding['input_refs'].items():
        require(memory.pins.get(path) == sha and memory.buffers.get(path) is buffers[path],
                'retained original byte object changed: ' + path)
    anchors = memory._prepared_context_byte_objects
    require(type(anchors) is tuple and len(anchors) == len(memory.pins),
            'original byte-object anchor census changed')
    for path, raw in anchors:
        require(memory.buffers.get(path) is raw,
                'original sealed byte object changed: ' + path)
    history_ref = result['history_ref']
    require(memory.pins.get(history_ref['path']) == history_ref['sha256'] and
            digest(memory.buffers[history_ref['path']]) == history_ref['sha256'] and
            digest(encode(result['history'])) == history_ref['sha256'],
            'generated history changed after preparation')
    prepared_snapshot(memory)
    return returned
