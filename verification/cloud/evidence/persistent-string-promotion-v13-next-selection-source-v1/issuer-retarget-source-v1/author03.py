"""Exclude separate declared binding/history paths from dynamic peer authority."""
import ast,hashlib
from pathlib import Path
O=Path(__file__).parent.resolve();raw=(O/'build.draft02.py').read_bytes();assert hashlib.sha256(raw).hexdigest()=='40af8bdb9b4eda3249208b741c9f842649c81e702e6e133bae8a355e64288b41'
a="and peer_ref['path']not in report['runtime_checked_files'],'review paths separate from issuer/request/source outputs')"
b="and peer_ref['path']not in report['runtime_checked_files']and peer_ref['path']not in report['separate_required_runtime_data_inputs'],'review paths separate from issuer/request/source outputs and declared data inputs')"
s=raw.decode();assert s.count(a)==1;s=s.replace(a,b);ast.parse(s)
with(O/'build.draft03.py').open('xb')as f:f.write(s.encode())
print({'sha256':hashlib.sha256(s.encode()).hexdigest(),'bytes':len(s.encode())})
