#!/usr/bin/env python3
"""Complete compile-only evidence after rocq_save_batch.py stops.

Read the existing batches once, including files skipped by origin recovery.
Store just missing non-object files and directories. The terminal manifest is
the publication marker. Require its independent digest on verify or restore.
"""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import stat
import tarfile
from tempfile import TemporaryDirectory

import rocq_diagnostic_archive as retry
import rocq_save_batch as batch
from restore_rocq_origins import LINKED, LINKED_INDEX, check, digest

ARCHIVE = 'terminal.tar.gz'
MANIFEST = 'terminal.json'
FLAGS = dict(proof_acceptance=False, full_port_complete=False, recursive_kernel_checked=False)
LIMIT = 1 << 30
MAX_ROWS = 100_000
MAX_FILE = 128 << 20


def read(path, limit=MAX_FILE):
    with retry.directory(path.parent) as fd:
        return retry.read_at(fd, path.name, limit=limit)


def scan(folder, known=None):
    """Read non-object bytes. Compare and share already-loaded payloads."""
    tree = {}
    total = 0

    def visit(fd, prefix):
        nonlocal total
        before = os.fstat(fd)
        tree[prefix] = (stat.S_IMODE(before.st_mode), None)
        for leaf in sorted(os.listdir(fd)):
            path = prefix + '/' + leaf if prefix else leaf
            retry.parts(path)
            st = os.stat(leaf, dir_fd=fd, follow_symlinks=False)
            mode = stat.S_IMODE(st.st_mode)
            check(len(tree) < MAX_ROWS and mode <= 0o777, 'bad size or mode: '+path)
            if stat.S_ISDIR(st.st_mode):
                child = os.open(leaf, retry.DIRECTORY, dir_fd=fd)
                try:
                    check(retry.snapshot(os.fstat(child)) == retry.snapshot(st), 'directory replaced')
                    visit(child, path)
                finally:
                    os.close(child)
            else:
                check(stat.S_ISREG(st.st_mode) and st.st_nlink == 1, 'unsafe member: '+path)
                if not path.endswith('.vo'):
                    total += st.st_size
                    check(total <= LIMIT, 'oversized evidence')
                    current = (mode, retry.read_at(fd, leaf, st, MAX_FILE))
                    if known is not None and path in known:
                        check(known[path] == current, 'stored tree differs: '+path)
                        current = known[path]
                    tree[path] = current
        check(retry.snapshot(os.fstat(fd)) == retry.snapshot(before), 'directory changed')

    with retry.directory(folder) as root:
        visit(root, '')
    return tree


def pieces(folder, name):
    """Hash the same bytes we parse, including split archives in exact numeric order."""
    files = sorted(folder.glob(name + '.part-*'))
    if files:
        check(not os.path.lexists(folder/name) and 2 <= len(files) <= 1000 and
              files == [folder/f'{name}.part-{n:03d}' for n in range(len(files))],
              'mixed or misnumbered parts: '+name)
    else:
        files = [folder/name]
    data, hashes = io.BytesIO(), {}
    for p in files:
        raw = read(p)
        check(raw and data.tell()+len(raw) <= LIMIT, 'empty or oversized input')
        hashes[p.name] = digest(raw)
        data.write(raw)
    data.seek(0)
    return data, hashes


def members(folder, root, archive, expected, tree, *, terminal=False):
    """Only consume inert regular bytes. Tar headers never select filesystem targets."""
    data, hashes = pieces(folder, archive)
    check(digest(data.getbuffer()) == expected, 'archive digest differs: '+archive)
    seen, objects = set(), {}
    total = sum(len(v) for _,v in tree.values() if v is not None)
    with gzip.GzipFile(fileobj=data, mode='rb') as stream, tarfile.open(
            fileobj=stream, mode='r:') as tar:
        for item in tar:
            parts = retry.parts(item.name)
            name = '/'.join(parts[1:])
            check(parts[0] == root and name not in seen and name not in tree,
                  'duplicate, overlapping or foreign member: '+item.name)
            check(len(tree)+len(objects) < MAX_ROWS and 0 <= item.mode <= 0o777
                  and 0 <= item.size <= MAX_FILE and item.sparse is None
                  and tar.offset <= 2*LIMIT, 'invalid tar member: '+item.name)
            seen.add(name)
            if terminal and item.isdir() and not item.size:
                tree[name] = (item.mode, None)
                continue
            check(name and item.type in (tarfile.REGTYPE,tarfile.AREGTYPE),
                  'unsafe tar type: '+item.name)
            if name.endswith('.vo'):
                check(not terminal, 'object in supplement')
                with tar.extractfile(item) as src:
                    objects[name] = hashlib.file_digest(src, 'sha256').hexdigest()
                continue
            total += item.size
            check(total <= LIMIT, 'oversized evidence')
            content = tar.extractfile(item).read()
            check(len(content) == item.size, 'short member: '+name)
            tree[name] = (item.mode, content)
        # next() consumed the first all-zero terminal block. Check the other,
        # limit padding and force the gzip trailer CRC before trusting the archive.
        tail = stream.read(1 << 20)
        check(512 <= len(tail) < 1 << 20 and not any(tail), 'bad tar terminator')
    return seen, objects, hashes


def doc(tree, name):
    return retry.parse(tree[name][1])


def load_batches(folder, original):
    """Recheck the save_batch manifest chain and actual member sets, once per batch."""
    manifests = sorted(folder.glob('compiled-*.json'))
    check(manifests, 'no batches')
    tree, pins, used = {}, {}, set()
    start = 1
    root = original.name
    check(re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_-]*',root), 'bad build name')
    for path in manifests:
        raw = read(path)
        rec = retry.parse(raw)
        pins[path.name] = digest(raw)
        end = rec['end']
        check(all(type(rec[k]) is int for k in ('start','end','files','new_compiles','reused'))
              and rec['build']==str(original) and rec['start']==start<=end
              and path.stem == f'compiled-{start:04d}-{end:04d}'
              and rec['file']==path.stem+'.tar.gz' and all(rec[k] is False for k in FLAGS),
              'wrong or discontinuous compiler batch')
        names, objects, parts = members(folder, root, rec['file'], rec['sha256'], tree)
        used.update(parts)
        if start == 1:
            order = doc(tree, 'coqdep.json')['order']
            plan = digest(tree['source-plan.json'][1])
            index = digest(tree['coqdep.json'][1])
            check(order and len(set(order)) == len(order)
                  and (root != LINKED or index == LINKED_INDEX), 'wrong coqdep index')
        group = order[start-1:end]
        check(end <= len(order) and rec['last']==group[-1] and rec['plan_sha256']==plan
              and rec['files']==len(names)
              and {p for p in names if p.startswith('compiled/')} ==
                  {'compiled/'+n+'.json' for n in group}
              and set(objects)=={n+'.vo' for n in group}, 'wrong batch contents')
        count = 0
        for n in group:
            marker = doc(tree, 'compiled/'+n+'.json')
            check(marker['module']==n and marker['object_sha256']==objects[n+'.vo'],
                  'wrong batch object: '+n)
            count += 'receipt' in marker
        check(rec['new_compiles']==count and rec['reused']==len(group)-count,
              'incorrect compiler counts')
        start = end+1
    actual = {p.name for pat in ('compiled-*.tar.gz', 'compiled-*.tar.gz.part-*')
              for p in folder.glob(pat)}
    check(actual == used, 'unpaired batch files')
    return tree, dict(batches=pins, through=start-1, coqdep_sha256=index, plan_sha256=plan)


def inventory(tree):
    check(tree.get('',(None,False))[1] is None, 'missing root')
    files, total = 0, 0
    index = hashlib.sha256()
    for name,(mode,data) in sorted(tree.items()):
        check(0 <= mode <= 0o777, 'bad mode')
        if name:
            parent = name.rpartition('/')[0]
            check(parent in tree and tree[parent][1] is None, 'missing directory: '+name)
        if data is not None:
            files += 1
            total += len(data)
        row = [name,mode,None if data is None else digest(data)]
        index.update(retry.encode(row)+b'\n')
    return dict(files=files,directories=len(tree)-files,retained_bytes=total,
                tree_sha256=index.hexdigest())


def summarize(original, tree, preserve_failure):
    result = doc(tree,'result.json')
    identity = doc(tree,'identity.json')
    check(identity['schema']=='rocq_incremental_linux_identity_v1'
          and result['schema']=='rocq_incremental_linux_result_v1'
          and identity['compile_only'] is True and result['compile_only'] is True
          and result['partial_certificate_issued'] is False
          and all(result[k] is False for k in FLAGS)
          and all(identity[k] is False for k in retry.FLAGS)
          and result['commands'][0]['receipt'].rpartition('/evidence/')[0] == str(original),
          'wrong terminal identity or status')
    report = dict(status=result['status'], **inventory(tree),
                  preservation_only=preserve_failure)
    if preserve_failure:
        check(result['status']=='failed' and result['failure'], 'only a recorded failure may be preserved')
    else:
        # Validate all receipt, dependency, origin and command joins, including
        # --keep-going source failures, blocked nodes and resource stops.
        entries = {p:retry.Entry(mode,0,data) for p,(mode,data) in tree.items()}
        report['accounting'] = retry.validate(original.name,entries)
    return report


def supplement(path, root, extra):
    with tarfile.open(path, 'x:gz', compresslevel=5) as tar:
        for name,(mode,content) in sorted(extra.items()):
            item = tarfile.TarInfo(root+'/'+name if name else root)
            item.mode = mode
            if content is None:
                item.type = tarfile.DIRTYPE
                tar.addfile(item)
            else:
                item.size = len(content)
                tar.addfile(item, io.BytesIO(content))


def metadata(original, info, summary, extra, archive_hash, hashes):
    return dict(schema='rocq_terminal_evidence_v1', build=str(original), **FLAGS, **info,
                **summary, additional_files=sum(v is not None for m,v in extra.values()),
                additional_bytes=sum(len(v) for m,v in extra.values() if v is not None),
                unbatched_markers=sum(n.startswith('compiled/') and n.endswith('.json') for n in extra),
                file=ARCHIVE, sha256=archive_hash, parts=hashes)


def batch_snapshot(folder):
    return {p.name:retry.snapshot(p.lstat())
            for pattern in ('compiled-*.json','compiled-*.tar.gz','compiled-*.tar.gz.part-*')
            for p in folder.glob(pattern)}


def save(build, folder, *, preserve_failure=False, limit=batch.PART_BYTES):
    check(build.is_absolute() and build == build.resolve(strict=True), 'need physical absolute build path')
    check(not folder.resolve().is_relative_to(build), 'output inside build')
    with retry.directory(folder):
        check(not os.path.lexists(folder/MANIFEST) and not os.path.lexists(folder/ARCHIVE)
              and not any(folder.glob(ARCHIVE+'.part-*')), 'terminal evidence already exists')
    check((build/'result.json').is_file(), 'wait for result.json')
    initial = batch_snapshot(folder)
    tree, info = load_batches(folder, build)
    live = scan(build,tree)
    check(all(live.get(k)==v for k,v in tree.items()), 'missing previously archived member')
    extra = {p:v for p,v in live.items() if p not in tree}
    summary = summarize(build,live,preserve_failure)
    check('result.json' in extra, 'terminal result already in a batch')
    # Release the large batch and live trees before checking the finished capture.
    del tree, live
    with TemporaryDirectory(dir=folder) as tmp:
        archive = Path(tmp)/ARCHIVE
        supplement(archive,build.name,extra)
        pin = batch.sha(archive)
        check(inventory(scan(build,extra))['tree_sha256']==summary['tree_sha256'],
              'build changed during capture')
        check(batch_snapshot(folder)==initial, 'compiler batches changed')
        # The same publication routine handles both whole and split archives.
        published = batch.publish(archive,folder,pin,limit)
    restored = {}
    _,_,hashes = members(folder,build.name,ARCHIVE,pin,restored,terminal=True)
    check(restored == extra and len(hashes)==len(published), 'supplement readback differs')
    record = metadata(build,info,summary,extra,pin,hashes)
    check(batch_snapshot(folder)==initial, 'compiler batches changed during publication')
    raw = json.dumps(record,sort_keys=True,indent=2).encode()+b'\n'
    with retry.directory(folder) as fd:
        retry.create_file(fd,MANIFEST,raw)
        check(retry.read_at(fd,MANIFEST)==raw, 'manifest readback differs')
    return dict(record,manifest_sha256=digest(raw))


def write_tree(stage, root, tree):
    """Reserve an absent build name under a private staging parent. No overlays."""
    children = {}
    for name in tree:
        if name:
            children.setdefault(name.rpartition('/')[0], []).append(name)

    def write(fd, leaf, name):
        os.mkdir(retry.component(leaf),0o700,dir_fd=fd)
        child = os.open(leaf,retry.DIRECTORY,dir_fd=fd)
        try:
            for path in children.get(name,()):
                mode, raw = tree[path]
                tail = path.rpartition('/')[2]
                if raw is None:
                    write(child,tail,path)
                else:
                    retry.create_file(child,tail,raw,retry.Entry(mode,0,raw))
            os.fchmod(child,tree[name][0])
        finally:
            os.close(child)

    with retry.directory(stage) as fd:
        write(fd,root,'')
    check(scan(stage/root,tree)==tree,'restored bytes or modes differ')


def verify(folder, expected, *, compare=None, stage=None):
    raw = retry.read_path(folder/MANIFEST,expected)
    record = retry.parse(raw)
    original = Path(record['build'])
    check(original.is_absolute() and '..' not in original.parts, 'bad build path')
    tree, info = load_batches(folder,original)
    names,_,hashes = members(folder,original.name,ARCHIVE,record['sha256'],tree,terminal=True)
    extra = {p:tree[p] for p in names}
    check('result.json' in extra and type(record['preservation_only']) is bool,
          'missing terminal result')
    summary = summarize(original,tree,record['preservation_only'])
    actual = metadata(original,info,summary,extra,record['sha256'],hashes)
    check(retry.encode(actual)==retry.encode(record), 'terminal inventory or batch pins differ')
    if compare is not None:
        check(compare.name==original.name and scan(compare,tree)==tree, 'terminal tree differs')
    if stage is not None:
        write_tree(stage,original.name,tree)
    return dict(record,manifest_sha256=expected,compared=compare is not None,restored=stage is not None)


def main(argv=None):
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest='action',required=True)
    put = sub.add_parser('save')
    put.add_argument('build',type=Path)
    put.add_argument('evidence',type=Path)
    put.add_argument('--preserve-failure',action='store_true',
                     help='explicit preservation only for an unaccounted failed result')
    for action in ('verify','restore'):
        get = sub.add_parser(action)
        get.add_argument('evidence',type=Path)
        get.add_argument('--sha256',required=True,help='trusted terminal.json digest')
        get.add_argument('--compare',type=Path,help='compare original build, excluding regular .vo')
        if action=='restore':
            get.add_argument('--into',type=Path,required=True,help='private existing parent of absent build')
    args = cli.parse_args(argv)
    if args.action=='save':
        report = save(args.build,args.evidence,preserve_failure=args.preserve_failure)
    else:
        report = verify(args.evidence,args.sha256,compare=args.compare,stage=getattr(args,'into',None))
    print(json.dumps(report,sort_keys=True))


if __name__ == '__main__':
    main()
