"""Shared pure accounting predicate; Snapshot retains all physical observations."""
V9_PYTHON_ALIAS='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3'
V9_PYTHON_CANONICAL='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
V9_PYTHON_SHA='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'

def v9_validate_observed_input_closure(snapshot, canonical_gate, input_refs):
    """Account for the one historical alias without rewriting observed or input maps.

    Actual callers supply the real Snapshot: bind/paths and later finish retain
    lexical, target, ancestor and file identity checks. A retained pure caller
    models those labels only and makes no physical identity observation claim.
    """
    require(type(snapshot.files) is dict and type(input_refs) is dict,'complete observed and input maps')
    observed=dict(snapshot.files)
    for path,digest in observed.items():
        require(type(path) is str and Path(path).is_absolute() and str(Path(path))==path
                and '..' not in Path(path).parts,'canonical observed input spelling')
        if path==str(canonical_gate):
            continue  # Existing gate-file exception; the gate must not hash itself.
        lexical,resolved=snapshot.bind(path)
        require(str(lexical)==path,'observed lexical binding changed')
        accounted=path
        if path==V9_PYTHON_ALIAS:
            require(str(resolved)==V9_PYTHON_CANONICAL and digest==V9_PYTHON_SHA
                    and observed.get(V9_PYTHON_CANONICAL)==V9_PYTHON_SHA
                    and input_refs.get(V9_PYTHON_CANONICAL)==V9_PYTHON_SHA
                    and V9_PYTHON_ALIAS not in input_refs,'fixed Python alias target/hash/canonical pin')
            accounted=V9_PYTHON_CANONICAL
        else:
            require(str(resolved)==path,'unrecognized observed input alias')
        require(input_refs.get(accounted)==digest,
                'V9 finite map omits preimport, source, recipe or replayed historical input: '+path)
