"""Held fragment: compact only the explicitly allowlisted fresh metadata paths.

The reviewed embedding supplies Path, json, hashlib, os, need, ref, and the
two closed COMPACT_METADATA_* constants. Global encode/save are not replaced.
"""

def compact_metadata_bytes(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':'),
                       allow_nan=False) + '\n').encode()


def save_compact_metadata(path, value):
    need((type(path) is str or isinstance(path, Path)) and
         str(path) in COMPACT_METADATA_ARGUMENTS,
         'only exact allowlisted fresh compact metadata arguments')
    path = COMPACT_METADATA_ROOT / path
    raw = compact_metadata_bytes(value)
    with path.open('xb') as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    return ref(path, hashlib.sha256(raw).hexdigest())
