"""Finite checked-list transcription; never executes AguaL/Rocq or a provider."""


def run_checks(model):
    MOD, LIMIT, EPOCH, POOL = (model[k] for k in ("MOD", "LIMIT", "EPOCH", "POOL"))
    SLOTS, COUNTS = model["SLOTS"], model["COUNTS"]
    passed = []

    def check(name, condition):
        if not condition:
            raise AssertionError(name)
        passed.append(name)

    class BoundsFailure(Exception):
        pass

    def checked_reset(before):
        mem, events = dict(before), []

        def load(array, index):
            events.append(("read", array, index))
            if index >= len(mem.get(array, ())):
                raise BoundsFailure(("read", array, index))
            return mem[array][index]

        def save(array, index, value):
            events.append(("write", array, index))
            if index >= len(mem.get(array, ())):
                raise BoundsFailure(("write", array, index))
            mem[array] = mem[array][:index] + (value % MOD,) + mem[array][index + 1:]

        try:
            if load((1, False), 62) >= LIMIT:
                for sa in SLOTS:
                    cursor = (load((sa, True), 1) + 2) % MOD
                    count = (load((sa, True), 0) + 8) % MOD
                    assert count // 4 <= 8, "finite fixture bound only"
                    for _ in range(count // 4):
                        for offset in range(8):
                            save((sa, True), (cursor + offset) % MOD, 0)
                        cursor = (cursor + 8) % MOD
                save((1, False), 62, 0)
            save((1, False), 62, load((1, False), 62) + EPOCH)
            save((1, False), 1, 0)
            for index in COUNTS:
                save((1, False), index, 0)
            top = load((1, False), 0)
            if top >> 40 == 0:
                save((62, False), 0, top)
            save((1, False), 0, load((62, False), 0))
            return mem, events, None
        except BoundsFailure as failure:
            return None, events, failure.args[0]

    def pool_ok(mem):
        read = model["read"]
        top, saved = read(mem, (1, False), 0), read(mem, (62, False), 0)
        low, high = len(mem.get((0, False), ())), len(mem.get((0, True), ()))
        capacity = 2 * POOL - 1 if low < POOL and high < POOL else MOD
        return (len(mem.get((1, False), ())) > 0 and capacity < (1 << 63) and top <= capacity
                and (top < POOL or saved <= low)
                and top % POOL <= len(mem.get((0, bool((top >> 40) & 1)), ())))

    def slices_ok(mem):
        read = model["read"]
        top, saved = read(mem, (1, False), 0), read(mem, (62, False), 0)
        for tier in (0, 1):
            count = read(mem, (1, False), 36 + tier)
            assert count <= 2, "finite fixture census only"
            for index in range(count):
                offset = read(mem, (35, bool(tier)), 4 * index + 1)
                length = read(mem, (35, bool(tier)), 4 * index + 2)
                if not model["live"](top, saved, offset, length) or (tier == 0 and offset >= POOL):
                    return False
        return True

    def make(epoch, top, saved):
        ctl = [0] * 63
        ctl[0], ctl[1], ctl[36], ctl[37], ctl[62] = top, 1, 1, 2, epoch
        q = top if top < POOL else saved
        length = min(q, 2)
        scratch_offset = POOL if top > POOL else 0
        scratch_length = 1 if top > 0 else 0
        mem = {(1, False): tuple(ctl), (62, False): (saved,),
               (0, False): tuple(range(16)), (0, True): tuple(range(16)),
               (35, False): (0, 0, length, 99),
               (35, True): (0, scratch_offset, scratch_length, 100) * 2}
        for sa in SLOTS:
            mem[(sa, True)] = (0, 0) + (88,) * 16
        return mem

    for epoch in (0, LIMIT - 1, LIMIT, LIMIT + EPOCH - 1):
        for top, saved in ((0, 16), (5, 2), (16, 0), (POOL + 1, 0), (POOL + 7, 5), (POOL + 16, 16)):
            before = make(epoch, top, saved)
            label = f"checked:{epoch}:{top}:{saved}"
            check(label + ":initial", pool_ok(before) and slices_ok(before))
            after, events, error = checked_reset(before)
            check(label + ":successful", after is not None and error is None)
            q = top if top < POOL else saved
            check(label + ":frontiers", after[(1, False)][0] == q == after[(62, False)][0])
            check(label + ":pool-ok", pool_ok(after))
            check(label + ":all-current-slices", slices_ok(after) and after[(1, False)][37] == 0)
            check(label + ":pool-record-bytes", all(after[a] == before[a] for a in ((0, False), (0, True), (35, False), (35, True))))
            check(label + ":pure-memory-correspondence", after == model["reset"](before))
            check(label + ":initial-access", len(before[(1, False)]) > 62 and len(before[(62, False)]) > 0)
            check(label + ":pt0-path", ("read", (62, False), 0) in events and (("write", (62, False), 0) in events) == (top < POOL))
            if epoch >= LIMIT:
                for sa in SLOTS:
                    table_events = [event for event in events if event[1] == (sa, True)]
                    check(label + f":cursor-before-count:{sa}", table_events[:2] == [("read", (sa, True), 1), ("read", (sa, True), 0)])
            else:
                check(label + ":ordinary-no-vacate-header", not any(event[1] in {(sa, True) for sa in SLOTS} for event in events))
            absent = dict(before)
            absent[(62, False)] = ()
            _, _, failed = checked_reset(absent)
            check(label + ":missing-pt0-fails", failed == ("write" if top < POOL else "read", (62, False), 0))
    # Ordinary reset never visits slot headers; wrap requires every reached
    # vacate access. Missing an unrelated table cannot be hidden by NameStores.
    for epoch in (0, LIMIT):
        before = make(epoch, 5, 2)
        before[(3, True)] = ()
        after, events, error = checked_reset(before)
        check(f"non-name-table:{epoch}", (after is not None) == (epoch < LIMIT))
        if epoch >= LIMIT:
            check("wrap-missing-non-name-header", error == ("read", (3, True), 1))
            check("wrap-empty-header-event-order", events == [("read", (1, False), 62), ("read", (3, True), 1)])
    before = make(LIMIT, 5, 2)
    before[(3, True)] = (0,)
    after, events, error = checked_reset(before)
    check("wrap-one-element-header-fails-at-cursor", after is None and error == ("read", (3, True), 1))
    check("wrap-one-element-header-no-count-read", events == [("read", (1, False), 62), ("read", (3, True), 1)])
    before = make(LIMIT, 5, 2)
    before[(3, True)] = (MOD - 8, 0)
    after, events, error = checked_reset(before)
    check("wrap-two-element-zero-count-success", after is not None and error is None)
    check("wrap-two-element-zero-count-order", events[1:3] == [("read", (3, True), 1), ("read", (3, True), 0)])
    check("wrap-two-element-zero-count-no-stores", not any(event[0] == "write" and event[1] == (3, True) for event in events))
    for size in (0, 1, 37, 62):
        before = make(0, 5, 2)
        before[(1, False)] = before[(1, False)][:size]
        _, _, error = checked_reset(before)
        check(f"missing-ctl62:{size}", error == ("read", (1, False), 62))
    before = make(0, POOL + 7, 5)
    after, _, _ = checked_reset(before)
    check("old-scratch-live-slice-invalidated", model["live"](POOL + 7, 5, POOL, 1) and not model["live"](after[(1, False)][0], after[(62, False)][0], POOL, 1))
    # Omitting the persistent offset condition permits a high-tier slice that
    # is valid before reset and invalid afterward. No such slice satisfies the
    # theorem's RecordSliceLive at tier zero.
    check("persistent-offset-condition-required", POOL >= POOL and model["live"](POOL + 7, 5, POOL, 1) and not model["live"](5, 5, POOL, 1))
    return {"scope": "finite checked-list transcription only; not actual AguaL or Rocq execution",
            "passed": len(passed), "case_names": passed, "compiler_kernel_or_actual_execution": False,
            "full_port_complete": False}
