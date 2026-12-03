#!/usr/bin/env python3
"""Emit a source-hashed provisional dependency plan; never proof acceptance.

Only the repository's simple From ConLeche Require syntax is supported.
The plan must be compared with actual coqdep output before building; this parser
is deliberately not a replacement for Rocq's dependency analyzer.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
PUSH = ['AguaLTypedNameStringInternModel', 'AguaLTypedNameStringInternPush',
        'AguaLTypedNameStringInternSlices', 'AguaLTypedNameStringInternPushWF']
WRITER = ['AguaLFrontStringCoreGrowth', 'AguaLFrontTypedStringQuery', 'AguaLFrontTypedStringLoaded']


def uncomment(text):
    result = []
    depth = 0
    i = 0
    quoted = False
    while i < len(text):
        pair = text[i:i + 2]
        if depth:
            if pair == '(*':
                depth += 1
                i += 2
            elif pair == '*)':
                depth -= 1
                i += 2
            else:
                i += 1
            result.append(' ')
        elif quoted:
            if pair == '""':
                result.extend('  ')
                i += 2
            else:
                if text[i] == '"':
                    quoted = False
                result.append(' ')
                i += 1
        elif pair == '(*':
            depth += 1
            result.extend('  ')
            i += 2
        elif text[i] == '"':
            quoted = True
            result.append(' ')
            i += 1
        else:
            result.append(text[i])
            i += 1
    if depth or quoted:
        raise ValueError('unterminated comment or string')
    return ''.join(result)


def imports(path):
    text = uncomment(path.read_text())
    pattern = r'\bFrom\s+(ConLeche|Stdlib|Coq)\s+Require\s+(?:Import|Export)\s+([\w.\s]+?)\.(?=\s|$)'
    dependencies = []
    for match in re.finditer(pattern, text):
        if match[1] == 'ConLeche':
            for name in match[2].split():
                if '.' in name:
                    raise ValueError(f'qualified local module requires authoritative coqdep: {path}: {name}')
                dependencies.append(name)
    remaining = re.sub(pattern, '', text)
    # A vernacular terminator has whitespace (or EOF) after its period.
    # A period inside a qualified identifier, e.g. C.Load or
    # SourceLiveCommands.Load, does not begin a new command.
    if re.search(r'(?:^|\.(?=\s|$))\s*(?:From\s+\S+\s+)?(?:Require|Load)\s+', remaining):
        raise ValueError(f'unsupported dependency directive: {path}')
    return sorted(set(dependencies))


def plan(targets, root=ROOT, extra_roots=()):
    index = {}
    for directory in (root / 'rocq', root / 'verification/x64/generated', *extra_roots):
        for path in directory.rglob('*.v'):
            if path.stem in index:
                if path.read_bytes() == index[path.stem].read_bytes():
                    continue  # identical generated copy; retain repository source
                raise ValueError(f'conflicting duplicate module: {path.stem}')
            index[path.stem] = path
    order, visiting, visited, entries = [], set(), set(), {}
    def visit(name):
        if name in visited:
            return
        if name in visiting:
            raise ValueError(f'dependency cycle: {name}')
        visiting.add(name)
        path = index[name]
        deps = imports(path)
        entries[name] = {'path': str(path.relative_to(root)) if path.is_relative_to(root) else str(path), 'sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
                         'imports': deps}
        for dep in deps:
            visit(dep)
        visiting.remove(name)
        visited.add(name)
        order.append(name)
    for target in targets:
        visit(target)
    return {'schema': 1, 'scope': 'provisional source dependency analysis; confirm with coqdep',
            'proof_acceptance': False, 'full_port_complete': False,
            'targets': targets, 'module_count': len(order), 'order': order, 'modules': entries}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--group', choices=['push', 'writer', 'both'], default='both')
    parser.add_argument('--target', action='append', help='Explicit target module; repeat for multiple targets')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--extra-root', action='append', default=[], type=Path)
    args = parser.parse_args()
    result = plan(args.target or (PUSH if args.group == 'push' else WRITER if args.group == 'writer' else PUSH + WRITER), extra_roots=args.extra_root)
    text = json.dumps(result, indent=2, sort_keys=True) + '\n'
    if args.output:
        with args.output.open('x') as output:
            output.write(text)
    else:
        print(text, end='')
