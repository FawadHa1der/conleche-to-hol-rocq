"""Finite physical table transcriptions, not a Rocq/Lean execution or proof."""
import copy


def run_checks(model, checked_reset):
    MOD, LIMIT, EPOCH, POOL = (model[k] for k in ("MOD", "LIMIT", "EPOCH", "POOL"))
    SEED, PRIME, GOLDEN = 14695981039346656037, 1099511628211, 11400714819323198485
    schemas = {"anon": (33, 34, 1, 34, 0), "str": (35, 36, 4, 36, 1), "num": (37, 38, 2, 38, 2)}
    passed = []

    def check(name, condition):
        if not condition:
            raise AssertionError(name)
        passed.append(name)

    def step(h, value):
        return ((h ^ value) * PRIME) % MOD

    def hash_key(kind, key):
        if kind == "anon":
            return SEED
        if kind == "num":
            return step(step(SEED, key[0]), key[1])
        h = SEED
        for value in key[1]:
            h = step(h, value)
        return step(h, key[0])

    def home(h, n):
        product = h * GOLDEN % MOD
        return ((product ^ (product >> 32)) * n) // MOD

    def handle(tag, tier, index):
        return tier * (1 << 31) + tag * (1 << 26) + index

    def read(mem, array, index):
        return model["read"](mem, array, index)

    def tier_relation(mem, tier, kind, table):
        ra, sa, width, ca, tag = schemas[kind]
        nodes, entries = table["nodes"], table["entries"]
        c = read(mem, (1, False), ca + tier)
        slots = mem[(sa, bool(tier))]
        n, off = (slots[0] + 8) % MOD, slots[1]
        base = read(mem, (1, False), 62) * tier % MOD
        if c != len(nodes) or c > (1 << 26) or width * c > len(mem[(ra, bool(tier))]):
            return False

        def value(j):
            return model["decode"](read(mem, (sa, bool(tier)), off + 2 + 2*j), base)

        def slot_key(j):
            return read(mem, (sa, bool(tier)), off + 3 + 2*j)

        def find(key):
            return next((h for k, h in entries if k == key), None)

        for i, key in enumerate(nodes):
            if find(key) != handle(tag, tier, i):
                return False
            record = mem[(ra, bool(tier))][width*i:width*(i+1)]
            if kind == "str":
                offset, size = record[1:3]
                payload = tuple(read(mem, (0, bool((address >> 40) & 1)), address % POOL)
                                for address in range(offset, offset + size))
                if (record[0], payload) != key or record[3] != hash_key(kind, key):
                    return False
            if kind == "num" and tuple(record) != key:
                return False
        for key, h in entries:
            i = h & ((1 << 26) - 1)
            if find(key) == h and (i >= len(nodes) or nodes[i] != key):
                return False
        for j in range(n):
            v = value(j)
            if v > c:
                return False
            if v and slot_key(j) != (0 if kind == "anon" else hash_key(kind, nodes[v-1])):
                return False
        for i, key in enumerate(nodes):
            start = home(hash_key(kind, key), n)
            found = False
            for distance in range(n):
                v = value((start + distance) % n)
                if v == i + 1:
                    found = True
                    break
                if v == 0:
                    break
            if not found:
                return False
        return True

    def stores(mem, graph):
        ctl = mem[(1, False)]
        if (ctl[1] != 0) != graph["on"] or ctl[62] >= LIMIT + EPOCH:
            return False
        for tier in (0, 1):
            for kind, (ra, sa, width, ca, tag) in schemas.items():
                xs = mem[(sa, bool(tier))]
                n, off = (xs[0] + 8) % MOD, xs[1]
                if ca + 2 > len(ctl) or not (len(xs) < (1 << 61) and n >= 8 and n % 8 == 0
                                            and 2 + off + 2*n <= len(xs) and (tier != 0 or off == 0)):
                    return False
                if not tier_relation(mem, tier, kind, graph["tiers"][tier][kind]):
                    return False
        return True

    def make(epoch, on, shifted):
        ctl = [0] * 63
        ctl[0], ctl[1], ctl[62] = POOL + 16, int(on), epoch
        mem = {(1, False): tuple(ctl), (62, False): (16,),
               (0, False): tuple(range(65, 81)), (0, True): tuple(range(81, 97))}
        graph = {"on": on, "tiers": {0: {}, 1: {}}}
        # Same FNV hash, distinct complete numeric keys; lookup cannot use hash
        # equality as key equality. Parent validity is outside NameStores/NWF.
        numeric = ((0, 11), (1, step(SEED, 0) ^ 11 ^ step(SEED, 1)))
        keys = {"anon": (None,), "str": ((0, (65,)), (1, (66,))), "num": numeric}
        for sa in model["SLOTS"]:
            mem[(sa, True)] = (MOD - 4, 0) + (77,) * 8  # count four, no other-table TierLayout
        for tier in (0, 1):
            for kind, (ra, sa, width, ca, tag) in schemas.items():
                nodes = keys[kind]
                table = {"nodes": nodes, "derived": tuple(900 + i for i in range(len(nodes))),
                         "entries": tuple((key, handle(tag, tier, i)) for i, key in enumerate(nodes))}
                graph["tiers"][tier][kind] = table
                ctl[ca + tier] = len(nodes)
                records = []
                for i, key in enumerate(nodes):
                    if kind == "anon":
                        records += [999]
                    elif kind == "num":
                        records += list(key)
                    else:
                        records += [key[0], i, 1, hash_key(kind, key)]
                mem[(ra, bool(tier))] = tuple(records)
                off = 8 if tier and shifted else 0
                slots = [0, off] + [0] * (off + 16)
                base = epoch * tier
                for j in range(8):
                    slots[off + 2 + 2*j] = base
                    slots[off + 3 + 2*j] = 123456
                for i, key in enumerate(nodes):
                    j = home(hash_key(kind, key), 8)
                    while model["decode"](slots[off + 2 + 2*j], base):
                        j = (j + 1) % 8
                    slots[off + 2 + 2*j] = base + i + 1
                    slots[off + 3 + 2*j] = 0 if kind == "anon" else hash_key(kind, key)
                mem[(sa, bool(tier))] = tuple(slots)
        mem[(1, False)] = tuple(ctl)
        return mem, graph

    def dropped(graph):
        return {"on": False, "tiers": {0: copy.deepcopy(graph["tiers"][0]),
                1: {kind: {"nodes": (), "derived": (), "entries": ()} for kind in schemas}}}

    for epoch in (0, LIMIT - 1, LIMIT, LIMIT + EPOCH - 1):
        for on in (False, True):
            for shifted in (False, True):
                before, graph = make(epoch, on, shifted)
                label = f"stores:{epoch}:{on}:{shifted}"
                check(label + ":initial", stores(before, graph))
                nums = graph["tiers"][0]["num"]["nodes"]
                check(label + ":true-fnv-collision", nums[0] != nums[1] and hash_key("num", nums[0]) == hash_key("num", nums[1]))
                after, _, failure = checked_reset(before)
                check(label + ":checked-success", after is not None and failure is None)
                final_graph = dropped(graph)
                check(label + ":dropped-full-finite-relation", stores(after, final_graph))
                check(label + ":persistent-all-columns-and-map", final_graph["tiers"][0] == graph["tiers"][0])
                check(label + ":scratch-all-columns-empty", all(not value for table in final_graph["tiers"][1].values() for value in table.values()))
                check(label + ":old-scratch-graph-rejected", not stores(after, graph))
                corrupt = dict(after)
                xs = list(corrupt[(35, False)]);xs[3] ^= 1;corrupt[(35, False)] = tuple(xs)
                check(label + ":stored-string-hash-corruption-rejected", not stores(corrupt, final_graph))
                bad_graph = copy.deepcopy(final_graph)
                table = bad_graph["tiers"][0]["num"]
                table["entries"] = (table["entries"][0], (table["entries"][1][0], table["entries"][0][1]))
                check(label + ":collision-map-corruption-rejected", not stores(after, bad_graph))
                corrupt = dict(after)
                xs = list(corrupt[(34, False)]);xs[2] = after[(1, False)][62] + 100;corrupt[(34, False)] = tuple(xs)
                check(label + ":persistent-generation-corruption-rejected", not stores(corrupt, final_graph))
    return {"scope": "finite supplied physical table transcription; no actual interpreter or kernel result",
            "passed": len(passed), "case_names": passed, "compiler_kernel_or_actual_execution": False,
            "full_port_complete": False}
