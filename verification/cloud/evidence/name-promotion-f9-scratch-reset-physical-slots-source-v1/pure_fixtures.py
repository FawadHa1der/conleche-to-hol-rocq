"""Additional finite tests of the frozen supplied memory transcription."""


def run_checks(model):
    passed = []
    MOD, SLOTS, vacate = model["MOD"], model["SLOTS"], model["vacate"]

    def check(name, condition):
        if not condition:
            raise AssertionError(name)
        passed.append(name)

    def folded(arrays, mem):
        for sa in arrays:
            mem = vacate(mem, sa)
        return mem

    for count, offset in ((0, 0), (4, 0), (8, 0), (12, 3), (4, MOD - 2), (8, MOD - 4)):
        before = {(1, False): (101, 102), (62, False): (103,), (99, True): (104, 105)}
        for sa in SLOTS:
            before[(sa, True)] = ((count - 8) % MOD, offset) + tuple(range(16))
            before[(sa, False)] = (sa, sa + 1)
        forward = folded(SLOTS, before)
        reverse = folded(tuple(reversed(SLOTS)), before)
        check(f"distinct-order:{count}:{offset}", forward == reverse)
        for selected in SLOTS:
            expected = vacate(before, selected)
            check(f"selected:{count}:{offset}:{selected}", forward[(selected, True)] == expected[(selected, True)])
        check(f"external-frame:{count}:{offset}", all(forward[a] == before[a] for a in before if a not in {(sa, True) for sa in SLOTS}))
        check(f"sizes:{count}:{offset}", all(len(forward[a]) == len(before[a]) for a in before))
    # Without distinctness, a malformed selected header can be cleared by the
    # first vacate and change the second vacate's count/cursor. This is a pure
    # counterpart counterexample, not a successful-call/layout witness.
    malformed = {(34, True): (MOD - 4, MOD - 2) + (99,) * 16}
    one = vacate(malformed, 34)
    two = folded((34, 34), malformed)
    check("duplicate-selected-counterexample", two[(34, True)] != one[(34, True)])
    check("membership-required-counterexample", folded((), malformed)[(34, True)] != one[(34, True)])
    # Equal selected arrays, unrelated surrounding memory, equal projection.
    left = {(34, True): (0, 0) + (77,) * 16, (1, False): (5,)}
    right = {(34, True): left[(34, True)], (1, False): (9, 10, 11), (99, True): (7,)}
    check("selected-array-congruence", vacate(left, 34)[(34, True)] == vacate(right, 34)[(34, True)])
    return {"scope": "finite supplied-byte/list model checks, not Rocq execution", "passed": len(passed),
            "case_names": passed, "compiler_kernel_or_actual_execution": False, "full_port_complete": False}
