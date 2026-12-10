"""Preserved freezer correction: compare seven integrity fields, not access time."""
from pathlib import Path
import hashlib

source = Path(__file__).with_name('freeze_review.py')
raw = source.read_bytes()
assert hashlib.sha256(raw).hexdigest() == '21d25f28a9ec9e63a1623c07e21f30dd277f5f588f2769767efd0d3fa0b8855e'
text = raw.decode()
changes = [
    ('b = p.read_bytes(); assert p.lstat() == s',
     'b = p.read_bytes(); assert identity(p.lstat()) == identity(s)'),
    ('exact-pure-model-collection-v1.json freeze_review.py',
     'exact-pure-model-collection-v1.json freeze_review.py freeze_review_v2.py exact-freeze-failure-v1.json reviewer-freeze-correction.json'),
    ('One reviewer harness failure is preserved: the initial unsupported-import check matched ordinary proof variables named Load. The additive successor changes exactly that regex to require a command boundary. The corrected closure census passed. No author bytes were changed, and no compiler attempt occurred. All three author first drafts remain preserved.',
     'Two reviewer harness failures are preserved. The initial unsupported-import check matched ordinary proof variables named Load; its additive successor changes exactly that regex to require a command boundary. The corrected closure census passed. The first freezer attempt compared access time as well as integrity metadata, so reading a new evidence file caused refusal before any output was written. The additive freezer compares the intended seven fields (device, inode, mode, links, size, mtime_ns, ctime_ns), excluding read-updated access time. No author bytes were changed, and no compiler attempt occurred. All three author first drafts remain preserved.'),
    ("'reviewer_failure_preserved':PINS[D+'reviewer-census-correction.json'],",
     "'reviewer_failure_preserved':PINS[D+'reviewer-census-correction.json'],\n    'reviewer_freeze_failure_preserved':PINS[D+'reviewer-freeze-correction.json'],")
]
for old,new in changes:
    assert text.count(old) == 1
    text = text.replace(old,new)
def identity(s):
    return (s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
exec(compile(text,str(source),'exec',dont_inherit=True,optimize=0),
     {'__name__':'independent_corrected_freezer','__file__':str(source),'identity':identity})
