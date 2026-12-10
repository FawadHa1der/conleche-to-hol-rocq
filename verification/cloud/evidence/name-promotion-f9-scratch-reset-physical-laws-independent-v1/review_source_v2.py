"""Narrow reviewer census correction; preserves failed V1 source and attempt."""
from pathlib import Path
import ast
import hashlib

source = Path(__file__).with_name('review_source.py')
raw = source.read_bytes()
assert hashlib.sha256(raw).hexdigest() == '38d968096c6f787bdf4dd73ca2d777f092e7e43689f32bc5a5431be3d4daef70'
tree = ast.parse(raw)
changes = 0
for node in ast.walk(tree):
    if isinstance(node, ast.Constant) and node.value == r'\b(?:Require|Load)\b':
        node.value = r'(?:^|\.(?=\s|$))\s*(?:From\s+\S+\s+)?(?:Require|Load)\s+'
        changes += 1
assert changes == 1
# V1 confused ordinary proof variable names such as eqn:Load with import
# directives. Only reject Require/Load at a vernacular-command boundary.
# This remains a provisional lexical source census, not a Rocq parser.
exec(compile(tree, str(source), 'exec', dont_inherit=True, optimize=0),
     {'__name__': 'independent_corrected_source_census', '__file__': str(source)})
