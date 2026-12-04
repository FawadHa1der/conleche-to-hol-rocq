"""Pure selected-toolchain frame verification through the caller's Snapshot.

No producer, subprocess, installation, environment mutation or lock imports.
Definitions are frozen source inputs; current bytes are checked only when an
explicitly authorized producer/auditor calls authenticate with its Snapshot.
"""
import os
from pathlib import Path, PurePosixPath
import re
import stat

from hol_remaining100_contract_v1 import CLOUD, require
from hol_remaining100_snapshot_v2 import same_json

FRAME_PATH=CLOUD/'hol-remaining100-toolchain-frame-v1.json'
FRAME_SHA='057ea1d88db78266b2e75b0ff5e0e100036ab74c1a8c5995a1f677221863d7aa'
INVENTORY_SHA='d84dda8a18059465e9424b3c8cd5acc0cb32756962ca1260806c7faab7302c25'


def digest(value):
    require(type(value)is str and re.fullmatch('[0-9a-f]{64}',value)is not None,'invalid toolchain hash')
    return value


def relative(value):
    require(type(value)is str and bool(value),'invalid toolchain relative path')
    p=PurePosixPath(value)
    require(not p.is_absolute() and str(p)==value and '..'not in p.parts and
            p.parts[0]in ('bin','lib') and len(p.parts)>1,'toolchain path escapes selected roots')
    return p


def validate_definition(frame,inventory):
    fields={'schema','prefix','roots','directories','files','installation_inventory','provenance',
            'historical_alias_identity_claimed','current_full_payload_authentication',
            'actual_payload_capture','proof_acceptance','full_port_complete'}
    require(type(frame)is dict and set(frame)==fields,'wrong toolchain frame fields')
    require(frame['schema']=='hol_remaining100_selected_toolchain_frame_v1','wrong toolchain frame schema')
    prefix=frame['prefix']
    require(type(prefix)is str and PurePosixPath(prefix).is_absolute() and
            str(PurePosixPath(prefix))==prefix and '..'not in PurePosixPath(prefix).parts,'invalid toolchain prefix')
    require(same_json(frame['roots'],['bin','lib']),'wrong complete toolchain roots')
    require(frame['historical_alias_identity_claimed']is False and
            frame['current_full_payload_authentication']is False and frame['actual_payload_capture']is None and
            frame['proof_acceptance']is False and frame['full_port_complete']is False,'expected frame claims actual/historical acceptance')
    for field in ('installation_inventory','provenance'):
        descriptor=frame[field]
        require(type(descriptor)is dict and set(descriptor)=={'path','sha256'},'wrong provenance descriptor')
        require(type(descriptor['path'])is str and Path(descriptor['path']).is_absolute() and
                '..'not in Path(descriptor['path']).parts,'invalid provenance path')
        digest(descriptor['sha256'])
    require(type(inventory)is dict and inventory.get('prefix')==prefix and
            inventory.get('full_port_complete')is False and type(inventory.get('sha256'))is dict,'wrong installed inventory')
    files=frame['files'];directories=frame['directories']
    require(type(files)is dict and files and type(directories)is list and
            all(type(x)is str for x in directories),'wrong frame member containers')
    require(directories==sorted(set(directories)),'unordered or duplicate frame directories')
    for name in directories:relative(name)
    require(set(files)==set(inventory['sha256']),'frame is not the complete installed payload set')
    implied=set()
    for name,row in files.items():
        path=relative(name)
        implied.update(str(p)for p in path.parents if str(p)not in ('.','bin','lib'))
        require(type(row)is dict and set(row)=={'kind','canonical_relative','link_target','sha256'},'wrong frame file fields')
        target=relative(row['canonical_relative'])
        require(digest(row['sha256'])==digest(inventory['sha256'][name]),'frame hash differs from installation inventory')
        if row['kind']=='regular':
            require(str(target)==name and row['link_target']is None,'regular file has alias metadata')
        else:
            require(row['kind']=='symlink' and type(row['link_target'])is str and row['link_target'], 'invalid frame kind/alias')
            link=PurePosixPath(row['link_target'])
            require(not link.is_absolute() and str(link)==row['link_target'] and '..'not in link.parts,
                    'alias escapes or uses noncanonical link spelling')
            require(str(path.parent/link)==str(target),'alias text and canonical target differ')
        require(row['canonical_relative']in files,'unlisted canonical toolchain target')
    require(set(directories)==implied and not set(directories)&set(files),'incomplete/excess frame directories')
    for row in files.values():
        target=files[row['canonical_relative']]
        require(target['kind']=='regular' and target['sha256']==row['sha256'],'alias target is not expected regular bytes')
    return frame


def load_definition(snapshot,data):
    frame=snapshot.json(FRAME_PATH,FRAME_SHA)
    descriptor=frame['installation_inventory']
    require(descriptor['path']==str(CLOUD/'linux-full-toolchain-inventory-v1.json') and
            descriptor['sha256']==INVENTORY_SHA,'wrong installation inventory anchor')
    inventory=snapshot.json(descriptor['path'],descriptor['sha256'])
    validate_definition(frame,inventory)
    require(frame['prefix']==data['prefix'] and len(frame['files'])==9733 and
            len(frame['directories'])==202 and sum(x['kind']=='symlink'for x in frame['files'].values())==5,
            'wrong selected complete toolchain frame')
    provenance=snapshot.json(frame['provenance']['path'],frame['provenance']['sha256'])
    require(provenance['schema']=='hol_remaining100_toolchain_provenance_v1' and
            provenance['prefix']==frame['prefix'] and provenance['current_full_payload_authentication']is False and
            provenance['current_full_payload_hash_capture']is None and
            provenance['historical_alias_identity_recorded_by_install_inventory']is False and
            provenance['proof_acceptance']is False and provenance['full_port_complete']is False,
            'wrong provenance scope')
    require(same_json(provenance['installation_inventory'],
            {**descriptor,'entries':9733}),'provenance inventory link differs')
    require(type(provenance['input_pins'])is dict,'missing provenance input pins')
    pins={str(FRAME_PATH):FRAME_SHA,descriptor['path']:descriptor['sha256'],
          frame['provenance']['path']:frame['provenance']['sha256']}
    for path,h in provenance['input_pins'].items():
        require(type(path)is str and Path(path).is_absolute() and Path(path).is_relative_to(CLOUD) and
                '..'not in Path(path).parts,'provenance input outside selected repository controls')
        digest(h)
        require(path not in pins or pins[path]==h,'conflicting provenance input pin')
        pins[path]=h
    canonical={}
    for path,h in pins.items():
        snapshot.file(path,h);_,actual=snapshot.bind(path)
        key=str(actual)
        require(key not in canonical or canonical[key]==h,'conflicting canonical provenance pin')
        canonical[key]=h
    return frame,canonical


def check_frame(snapshot,frame):
    """Check a validated expected definition against current guarded bytes."""
    prefix=Path(frame['prefix']);_,actual=snapshot.bind(prefix)
    require(str(actual)==str(prefix),'selected prefix alias/relocation is not authorized')
    observed={};root_metadata={}
    for name in frame['roots']:
        root=prefix/name
        _,actual=snapshot.bind(root)
        require(str(actual)==str(root) and stat.S_ISDIR(root.lstat().st_mode),
                'selected bin/lib root alias or non-directory refused')
        tree=snapshot.inventory(root)
        root_metadata[str(root)]=tree
        for rel,row in tree.items():observed[str(PurePosixPath(name)/rel)]=row
    require(set(observed)==set(frame['files'])|set(frame['directories']),'complete toolchain membership differs')
    for name in frame['directories']:
        kind,target=observed[name]
        require(type(kind)is int and kind==stat.S_IFDIR and target==str(prefix/name),'toolchain directory kind/target differs')
    inputs={}
    for name,row in frame['files'].items():
        kind,target=observed[name]
        expected_kind=stat.S_IFREG if row['kind']=='regular'else stat.S_IFLNK
        require(type(kind)is int and kind==expected_kind and
                target==str(prefix/row['canonical_relative']),'toolchain file kind/target differs: '+name)
        path=prefix/name
        if kind==stat.S_IFLNK:
            require(os.readlink(path)==row['link_target'],'toolchain raw alias target differs: '+name)
            snapshot.bind(path)
        require(target not in inputs or inputs[target]==row['sha256'],'conflicting canonical toolchain hashes')
        inputs[target]=row['sha256']
    # Refuse every unknown member/type/alias before reading any prefix payload.
    # Inventory bound all identities; tree's second pass must retain them and
    # registers full membership for the caller's final shared closure.
    for root,expected in root_metadata.items():
        require(snapshot.tree(Path(root))==expected,'toolchain changed after metadata validation')
    for name,row in frame['files'].items():snapshot.file(prefix/name,row['sha256'])
    return inputs


def merge_inputs(base,extra):
    merged=dict(base)
    for path,h in extra.items():
        require(path not in merged or merged[path]==h,'new toolchain frame conflicts with historical input: '+path)
        merged[path]=h
    return merged


def authenticate(snapshot,data):
    frame,metadata_inputs=load_definition(snapshot,data)
    return merge_inputs(metadata_inputs,check_frame(snapshot,frame))


def boundary():
    return {'selected_toolchain_frame_sha256':FRAME_SHA,
            'selected_toolchain_installation_inventory_sha256':INVENTORY_SHA}
