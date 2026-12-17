"""Read-only confirmation of a future saved seven-build index. No storage mutations."""
import argparse
import os
from pathlib import Path
import re
import stat

import rocq_startup_copies as copies
from rocq_diagnostic_archive import digest, encode, need, parse, directory, read_path

HERE = Path(__file__).resolve().parent
REVIEW = 'b06b4e51e41c5445c3d9d202bc57f0561265861239e59d182d71782361bb60d7'
MANIFEST = '6f60399a0c8e05381e6db681c5cb67159ae4d16874b2ace0971af1bee47462ea'
BASE = '/workspace/.proof-native/'


def validate(index, report):
    review, sizes = report['review'],report['sizes']
    need(set(index)=={'manifest_sha256','copies'} and index['manifest_sha256']==MANIFEST
         and review['manifest_sha256']==MANIFEST, 'wrong cache manifest')
    folders = index['copies']
    need(set(folders)==set(sizes['trials']), 'different build list')
    objects,unique = {},{}
    for name, rows in folders.items():
        expected=review['trials'][name]
        keys={leaf:fields[0] for leaf,fields in rows.items()}
        need(len(keys)==expected['candidate_count']
             and digest(encode(keys))==expected['candidate_map_sha256'], 'different selection')
        copies.check_rows(rows,keys)
        need(sum(row[3] for row in rows.values())==sizes['trials'][name]['bytes'],'different size')
        for leaf,(key,mode,mtime,size) in rows.items():
            need(re.fullmatch('[a-f0-9]{64}',key) and re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*\.vo',leaf)
                 and size>0 and unique.setdefault(key,size)==size, 'inconsistent objects')
            objects[BASE+name+'/'+leaf]=key
    need(digest(encode(objects))==review['complete_selection_sha256']
         and len(objects)==review['candidates']==sizes['matched']
         and len(unique)==review['unique_objects']==sizes['distinct']
         and sum(unique.values())==sizes['distinct_bytes'], 'different final selection')
    return dict(copies=len(objects),distinct=len(unique),bytes=sum(unique[k] for k in objects.values()))


def check_members(folder,rows,present):
    # Inspect regular metadata only. The recovery driver's check covers all bytes.
    with directory(folder) as fd:
        for leaf,(_,mode,mtime,size) in rows.items():
            try:
                meta=os.stat(leaf,dir_fd=fd,follow_symlinks=False)
            except FileNotFoundError:
                need(not present, 'missing copy '+leaf)
                continue
            need(present, 'remaining copy '+leaf)
            need(stat.S_ISREG(meta.st_mode) and meta.st_nlink==1
                 and meta.st_uid==os.geteuid() and meta.st_gid==os.getegid()
                 and [stat.S_IMODE(meta.st_mode),meta.st_mtime_ns,meta.st_size]==[mode,mtime,size]
                 and not os.listxattr('/proc/self/fd/'+str(fd)+'/'+leaf,follow_symlinks=False),
                 'atypical ownership, mode, timestamp, size or xattrs '+leaf)


if __name__=='__main__':
    cmd=argparse.ArgumentParser(description=__doc__)
    cmd.add_argument('index',type=Path)
    cmd.add_argument('index_sha256')
    cmd.add_argument('--state',choices=['present','absent'])
    args=cmd.parse_args()
    data=parse(read_path(args.index,args.index_sha256))
    summary=validate(data,parse(read_path(HERE/'verified.json',REVIEW)))
    if args.state:
        for name,rows in data['copies'].items():
            check_members(Path(BASE)/name,rows,args.state=='present')
    print(encode(dict(**summary,index_sha256=args.index_sha256,state=args.state,proof_acceptance=False,
                      full_port_complete=False)).decode())
