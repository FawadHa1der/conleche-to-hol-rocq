"""Bounded metadata-only gzip copy and full readback; no proof object/archive traversal."""
import datetime,gzip,hashlib,json,os,stat
from pathlib import Path
H=Path(__file__).resolve().parent;P=H.parent/'persistent-string-promotion-final-boundary-review-v8/physical-capture.json';EXPECTED='72e602e6cfb900e88c5804f2023260ca8194482d6427fbc502b53dd540ec8c27';SIZE=106489530;Z=H/'physical-capture.json.gz'
def ident(p):
 s=p.lstat();assert p.resolve()==p and stat.S_ISREG(s.st_mode) and s.st_nlink==1;return tuple(getattr(s,k) for k in ('st_dev','st_ino','st_size','st_mtime_ns','st_ctime_ns'))
before=ident(P);assert before[2]==SIZE<=128*2**20
h=hashlib.sha256();n=0
with P.open('rb') as src,Z.open('xb') as target:
 with gzip.GzipFile(filename='',mode='wb',fileobj=target,mtime=0,compresslevel=6) as out:
  while b:=src.read(1048576):n+=len(b);h.update(b);out.write(b)
 target.flush();os.fsync(target.fileno())
assert n==SIZE and h.hexdigest()==EXPECTED and ident(P)==before
h=hashlib.sha256();n=0
with gzip.open(Z,'rb') as src:
 while b:=src.read(1048576):n+=len(b);assert n<=SIZE;h.update(b)
assert n==SIZE and h.hexdigest()==EXPECTED and ident(P)==before
with P.open('rb') as src:assert hashlib.file_digest(src,'sha256').hexdigest()==EXPECTED
assert ident(P)==before
with Z.open('rb') as src:zh=hashlib.file_digest(src,'sha256').hexdigest()
r={'schema':'boundary_v8_physical_journal_portable_metadata_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':{'path':str(P),'sha256':EXPECTED,'bytes':SIZE},'compressed':{'path':str(Z),'sha256':zh,'bytes':Z.stat().st_size},'source_identity_before_and_after':before,'complete_original_hash_and_gzip_readback_verified':True,'original_retained_unchanged':True,'scope':'Only the completed boundary JSON journal was copied. No native proof object or failed proof generation payload was opened. This is not whole-generation preservation or proof acceptance.','proof_acceptance':False,'full_port_complete':False}
p=H/'manifest.json';p.open('x').write(json.dumps(r,sort_keys=True,indent=2)+'\n');print(json.dumps(r))
