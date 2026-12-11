"""Restore the exact portable boundary journal only when absent; never overwrite."""
import gzip,hashlib,os,tempfile
from pathlib import Path
H=Path(__file__).resolve().parent;P=H.parent/'persistent-string-promotion-final-boundary-review-v8/physical-capture.json';Z=H/'physical-capture.json.gz';EXPECTED='72e602e6cfb900e88c5804f2023260ca8194482d6427fbc502b53dd540ec8c27';SIZE=106489530
with Z.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()=='4f6066299f99677f75dacc94a23114d65f55e69e02988423fcec452965222005'
if P.exists():
 assert P.is_file() and not P.is_symlink() and P.stat().st_size==SIZE
 with P.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==EXPECTED
 print('Existing journal verified; unchanged.')
else:
 P.parent.mkdir(parents=True,exist_ok=True)
 with tempfile.NamedTemporaryFile(dir=H,delete=False,prefix='restore-',suffix='.partial') as out:
  tmp=Path(out.name);digest=hashlib.sha256();size=0
  with gzip.open(Z,'rb') as src:
   while b:=src.read(1048576):size+=len(b);assert size<=SIZE;digest.update(b);out.write(b)
  out.flush();os.fsync(out.fileno())
 assert size==SIZE and digest.hexdigest()==EXPECTED
 os.link(tmp,P);tmp.unlink()
 assert P.stat().st_nlink==1
 print('Exact journal restored: '+str(P))
