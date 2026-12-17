"""Match protected roster to historical archived .vo size ledgers only."""
from collections import Counter
import io, gzip, tarfile, json
import review
from review import E, TARGET, N, parse, need, read_path, digest


def estimate(selected,sizes,origins):
    for base in ['agua-worker-eq-copies-v1', 'agua-worker-guard-copies-v2', 'x64-rom-pair-copies-v1',
                 'agua-audit-object-storage-v1', 'agua-worker-copies-v5']:
        if 'audit-object-storage' in base:
            src = parse((E/base/'manifest.json').read_bytes())['trials']
            entries = [v['objects'] for v in src.values()]
        elif 'worker-copies' in base:
            entries = parse(gzip.decompress((E/base/'index.json.gz').read_bytes()))['copies'].values()
        else:
            entries = parse((E/base/'plan.json').read_bytes())['copies'].values()
        for row in entries:
            for leaf, value in row.items():
                if leaf.endswith('.vo'):
                    need(sizes.setdefault(value[0],value[3])==value[3],'size clash')
    missing=set(selected.values())-sizes.keys()
    extra={}
    for origin in sorted({origins[h] for h in missing}):
        path=E/origin/'new-compiler-outputs.tar.gz'
        if origin=='linux-fresh694-v1':
            path=E/'fresh694-linux-v1/build.tar.gz'
        if not path.is_file() or path.stat().st_size>24<<20 or sum(extra.values())>32<<20:
            continue
        extra[origin]=path.stat().st_size
        h=path.with_name(path.name+'.sha256').read_text().split()[0]
        with tarfile.open(fileobj=io.BytesIO(read_path(path,h)),mode='r:gz') as t:
            for member in t:
                if member.isfile() and member.name.endswith('.vo'):
                    value=digest(t.extractfile(member).read())
                    need(sizes.setdefault(value,member.size)==member.size,'conflicting size')
    known = {p:sizes[h] for p,h in selected.items() if h in sizes}
    distinct={h:sizes[h] for h in set(selected.values()) if h in sizes}
    unknown=set(selected.values())-sizes.keys()
    estimate={n:dict(copies=sum(p.startswith(N+n+'/') for p in selected),
                     bytes=sum(v for p,v in known.items() if p.startswith(N+n+'/')))
              for n in TARGET}
    bound=lambda n:n+(n>>12)+(n>>14)+(n>>25)+13
    size=lambda n:((n+4095)//4096)*4096
    return dict(matched=len(known),distinct=len(distinct),trials=estimate,
                archive_bytes_read=sum(extra.values()),unknown_counts=dict(Counter(origins[h] for h in unknown)),
                total_bytes=sum(known.values()),distinct_bytes=sum(distinct.values()),
                restore_blocks_bytes=sum(size(n) for n in known.values()),
                cache_files_bytes_upper=sum(size(bound(n)) for n in distinct.values()),
                proof_acceptance=False,full_port_complete=False)


if __name__=='__main__':
    report,selected,sizes,origins=review.review()
    print(json.dumps(dict(review=report,sizes=estimate(selected,sizes,origins)),indent=2,sort_keys=True))
