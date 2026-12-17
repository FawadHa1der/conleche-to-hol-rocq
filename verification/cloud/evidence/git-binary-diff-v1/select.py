"""Reproduce the exact candidate on a 514acbc43 baseline without changing Git."""
import hashlib
from pathlib import Path
import re
import sys

data = Path(sys.argv[1]).read_bytes()
if hashlib.sha256(data).hexdigest() != '7ff4ebfff2b802d9605f0bc1d48163559012f72dc3b18488706f4d1aa23380f0':
    raise ValueError('unexpected raw diff')
pattern = rb'verification/[a-zA-Z0-9._/-]+\.(?:gz|xz|zst|bin|part-?[0-9]+)'
paths = {x[4:] for x in data.split(b'\0') if x.startswith(b'-\t-\t') and re.fullmatch(pattern, x[4:])}
result = b''.join(b'/' + path + b' -diff\n' for path in sorted(paths))
if len(paths) != 1015 or hashlib.sha256(result).hexdigest() != 'e6c863e654796458f94d5fe589c5eff8281a5cc7da7b33861b7df68db28ddc02':
    raise ValueError('unexpected Git attributes')
sys.stdout.buffer.write(result)
