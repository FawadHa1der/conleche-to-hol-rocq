"""Bounded node-view/denotation transcription; no runtime or proof compiler.

These fragments exercise semantic composition boundaries. They do not model
the twelve-clause invariant, physical NameStores, hash tables, or actual calls.
"""
MOD = 1 << 64


def empty():
    return {"p": [[], [], []], "s": [[], [], []], "on": True}


def clone(st):
    return {"p": [list(t) for t in st["p"]], "s": [list(t) for t in st["s"]], "on": st["on"]}


def put(st, persistent, tag, row):
    table = st["p" if persistent else "s"][tag]
    h = (persistent, tag, len(table))
    table.append(row)
    return h


def view(st, h):
    persistent, tag, index = h
    if tag not in (0, 1, 2) or index < 0 or (not persistent and not st["on"]):
        return None
    table = st["p" if persistent else "s"][tag]
    if index >= len(table):
        return None
    return (0,) if tag == 0 else (tag, *table[index])


def count(st):
    return sum(len(t) for side in ("p", "s") for t in st[side])


def drop(st):
    out = clone(st)
    out["s"], out["on"] = [[], [], []], False
    return out


def denote_aux(st, fuel, h):
    if fuel == 0:
        return None
    node = view(st, h)
    if node is None:
        return None
    if node[0] == 0:
        return ("anon",)
    parent = denote_aux(st, fuel - 1, node[1])
    if parent is None:
        return None
    return ("str" if node[0] == 1 else "num", parent, node[2])


def denote(st, h):
    return denote_aux(st, count(st) + 1, h)


def word_projection(st):
    out = clone(st)
    for side in ("p", "s"):
        out[side][2] = [(parent, number % MOD) for parent, number in out[side][2]]
    return out


def promote_fragment(st, h):
    """Persistent interning on finite acyclic fragments, not nPromoteChecked."""
    if h[0]:
        return h
    node = view(st, h)
    assert node is not None
    tag = node[0]
    row = None if tag == 0 else (promote_fragment(st, node[1]), node[2])
    for index, old in enumerate(st["p"][tag]):
        if old == row:
            return (True, tag, index)
    return put(st, True, tag, row)


def run_checks():
    groups = []
    fuels = []
    for persistent_depth in range(1, 5):
        for scratch_depth in range(1, 5):
            for variant in range(3):
                st = empty()
                parent = put(st, True, 0, None)
                for i in range(persistent_depth - 1):
                    tag = 1 + (i + variant) % 2
                    payload = (0, 127, 194, 162) if tag == 1 else MOD - 1 - i
                    parent = put(st, True, tag, (parent, payload))
                target = parent
                for i in range(scratch_depth):
                    tag = 1 + (i + variant + 1) % 2
                    payload = (65, 0, 66, i) if tag == 1 else i + 19
                    target = put(st, False, tag, (target, payload))
                put(st, False, 0, None)  # Unrelated scratch row remains counted.
                reset = drop(st)
                assert count(st) + 1 != count(reset) + 1
                for tag in range(4):
                    for index in range(7):
                        h = (True, tag, index)
                        assert denote(reset, h) == denote(st, h)
                        assert denote(word_projection(reset), h) == denote(reset, h)
                assert denote(reset, target) is None
                groups.append("reset-all-persistent-optional")
                after = clone(st)
                result = promote_fragment(after, target)
                final = drop(after)
                assert result[0] and denote(final, result) == denote(st, target) is not None
                assert count(after) + 1 != count(final) + 1
                for tag in range(3):
                    for index in range(len(st["p"][tag])):
                        old = (True, tag, index)
                        assert view(st, old) is not None
                        assert denote(final, old) == denote(st, old)
                assert denote(word_projection(final), result) == denote(st, target)
                assert denote_aux(final, 1, result) is None
                fuels.append({"initial": count(st) + 1, "promoted": count(after) + 1, "final": count(final) + 1})
                groups.append("promote-drop-old-live-and-result")
    st = empty()
    root = put(st, True, 0, None)
    source = put(st, False, 2, (root, 7))
    absent = (True, 2, 0)
    assert view(st, absent) is None and denote(st, absent) is None
    after = clone(st)
    result = promote_fragment(after, source)
    final = drop(after)
    assert result == absent and denote(final, absent) == ("num", ("anon",), 7)
    absent_counterexample = {"old_persistent_handle": absent, "old_live": False,
                             "before": denote(st, absent), "after_reset": denote(final, absent)}
    groups.append("absent-old-persistent-counterexample")
    bad = empty()
    scratch_root = put(bad, False, 0, None)
    persistent_child = put(bad, True, 2, (scratch_root, 9))
    assert denote(bad, persistent_child) is not None and denote(drop(bad), persistent_child) is None
    groups.append("missing-persistent-child-lifetime-counterexample")
    for number in (0, 1, MOD - 1, MOD, MOD + 7):
        st = empty()
        root = put(st, True, 0, None)
        h = put(st, True, 2, (root, number))
        assert (denote(st, h) == denote(word_projection(st), h)) == (number < MOD)
        groups.append("numeric-word-bound")
    st = empty()
    root = put(st, True, 0, None)
    stale = put(st, False, 2, (root, 3))
    st["on"] = False
    assert count(st) == 2 and view(st, stale) is None and count(drop(st)) == 1
    groups.append("closed-scratch-rows-still-counted")
    assert any(row["initial"] != row["final"] for row in fuels)
    assert all(row["promoted"] != row["final"] for row in fuels)
    return {"passed": len(groups), "group_counts": {name: groups.count(name) for name in sorted(set(groups))},
            "canonical_fuel_rows": fuels, "absent_old_persistent_counterexample": absent_counterexample,
            "actual_call_fuel_or_memory_execution_modeled": False, "full_NWF_or_NameStores_modeled": False}
