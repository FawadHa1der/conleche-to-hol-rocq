"""Finite integer/list transcriptions only; not Rocq parsing or execution."""
import json

MOD = 1 << 64
LIMIT = 1 << 62
EPOCH = 1 << 32
POOL = 1 << 40
SLOTS = (3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 28, 30, 32, 34, 36, 38, 40)
COUNTS = (3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 27, 29, 31, 33, 35, 37, 39, 41)
NAMES = (34, 36, 38)


def word(n):
    return n % MOD


def decode(value, base):
    return 0 if value <= base else word(value - base)


def live(top, saved, offset, length):
    return offset + length <= top and (top < POOL or offset >= POOL or offset + length <= saved)


def read(mem, array, index):
    xs = mem.get(array, ())
    return xs[index] if index < len(xs) else 0


def store(mem, array, index, value):
    result = dict(mem)
    xs = list(mem.get(array, ()))
    if index < len(xs):
        xs[index] = word(value)
    result[array] = tuple(xs)
    return result


def vacate(mem, sa):
    array = (sa, True)
    count = word(read(mem, array, 0) + 8)
    cursor = word(read(mem, array, 1) + 2)
    assert count // 4 <= 8, "fixture bound, not a semantic premise"
    for _ in range(count // 4):
        for k in range(8):
            mem = store(mem, array, word(cursor + k), 0)
        cursor = word(cursor + 8)
    return mem


def reset(mem):
    if read(mem, (1, False), 62) >= LIMIT:
        for sa in SLOTS:
            mem = vacate(mem, sa)
        mem = store(mem, (1, False), 62, 0)
    mem = store(mem, (1, False), 62, read(mem, (1, False), 62) + EPOCH)
    mem = store(mem, (1, False), 1, 0)
    for index in COUNTS:
        mem = store(mem, (1, False), index, 0)
    top = read(mem, (1, False), 0)
    if top >> 40 == 0:
        mem = store(mem, (62, False), 0, top)
    return store(mem, (1, False), 0, read(mem, (62, False), 0))


def run_checks():
    passed = []

    def check(name, condition):
        if not condition:
            raise AssertionError(name)
        passed.append(name)

    for base in (0, 1, EPOCH - 1, LIMIT - EPOCH, LIMIT - 1):
        for cap in (0, 1, 1 << 26, 1 << 30):
            for value in sorted({0, base, word(base - 1), base + cap}):
                if decode(value, base) <= cap:
                    check(f"ordinary:{base}:{cap}:{value}", decode(value, word(base + EPOCH)) == 0)
    check("reject-overlarge-raw-slot", decode(MOD - 1, 0) > (1 << 26))
    check("no-ordinary-rule-at-word-wrap", decode(MOD - 1, word(MOD - EPOCH + EPOCH)) != 0)
    check("exact-wrap-final-base", word(0 + EPOCH) == EPOCH)
    for top, saved in ((0, 0), (9, 3), (POOL + 12, 9), (POOL + 12, 0)):
        q = top if top < POOL else saved
        for offset, length in ((0, 0), (0, 9), (8, 1), (9, 0), (POOL, 1)):
            if offset < POOL and live(top, saved, offset, length):
                check(f"slice:{top}:{saved}:{offset}:{length}", live(q, q, offset, length))
    check("scratch-slice-not-preserved", live(POOL + 12, 9, POOL, 1) and not live(9, 9, POOL, 1))
    for epoch in (0, LIMIT - 1, LIMIT, LIMIT + EPOCH - 1):
        for top, saved in ((7, 2), (POOL + 7, 5)):
            ctl = list(range(63))
            ctl[0], ctl[1], ctl[62] = top, 1, epoch
            before = {(1, False): tuple(ctl), (62, False): (saved,), (0, False): tuple(range(16)),
                      (0, True): tuple(range(20)), (99, True): (3, 4, 5)}
            for sa in SLOTS:
                # Only the three name blocks get TierLayout-shaped headers.
                # Other blocks include count=0,4,12 (not all layouts).
                count = 8 if sa in NAMES else (0, 4, 12)[sa % 3]
                offset = 8 if sa == 36 else 0
                length = offset + 2 + 2 * count
                xs = [word(count - 8), offset] + [91] * (length - 2)
                if sa in NAMES:
                    for j in range(count):
                        xs[offset + 2 + 2 * j] = epoch + (j % 3)
                before[(sa, True)] = tuple(xs)
                before[(sa, False)] = (0, 0) + (19,) * 16
            for record in (33, 35, 37):
                before[(record, False)] = (8, 9, 10, 11)
                before[(record, True)] = (12, 13, 14, 15)
            after = reset(before)
            label = f"reset:{epoch}:{top}"
            q = top if top < POOL else saved
            check(label + ":top-saved", read(after, (1, False), 0) == q == read(after, (62, False), 0))
            check(label + ":epoch", read(after, (1, False), 62) == (EPOCH if epoch >= LIMIT else epoch + EPOCH))
            check(label + ":sizes", all(len(after[a]) == len(before[a]) for a in before))
            check(label + ":counts", all(read(after, (1, False), index) == 0 for index in COUNTS))
            check(label + ":persistent-counts", all(read(after, (1, False), index) == read(before, (1, False), index) for index in NAMES))
            check(label + ":external-arrays", all(after[a] == before[a] for a in before if a not in {(1, False), (62, False)} and a not in {(sa, True) for sa in SLOTS}))
            for sa in NAMES:
                xs = after[(sa, True)]
                count, offset = word(xs[0] + 8), xs[1]
                check(label + f":name-header:{sa}", xs[:2] == before[(sa, True)][:2])
                check(label + f":free-name-slots:{sa}", all(decode(xs[offset + 2 + 2*j], read(after, (1, False), 62)) == 0 for j in range(count)))
    # The exact finite PoolOK-alone example: CTL has one zero word, both
    # pool arrays and PT0 are empty. Top is zero and its index is in room;
    # there is no PT0 element. This is not a full NameStores counterexample.
    witness = {(1, False): (0,), (62, False): (), (0, False): (), (0, True): ()}
    check("PoolOK-alone-no-PT0", len(witness[(1, False)]) > 0 and read(witness, (1, False), 0) == 0 and len(witness[(62, False)]) == 0)
    return {"scope": "finite supplied integer/list transcriptions; no actual Rocq or AguaL run", "passed": len(passed), "case_names": passed,
            "compiler_kernel_or_actual_execution": False, "full_port_complete": False}


if __name__ == "__main__":
    print(json.dumps(run_checks(), sort_keys=True))
