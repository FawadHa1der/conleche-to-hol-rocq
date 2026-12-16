"""Check the three service signatures and byte expansions against the pinned ELF."""
import os
from pathlib import Path
import re
import unittest

import x64_output_literals as lit
from inspect_x64_main_return import compact
from test_x64_output_literals import data


def table(source):
    return {name: bytes(map(int, re.findall(r'\d+', text)))
            for name, text in re.findall(r'Definition (\w+)Text : list Z := \[(.*?)\]', source)}


def check(service, line, literals, linkage):
    values = table(literals)
    puts, printf = (linkage[k]['slot'] for k in ('puts', 'printf'))
    s, l = compact(service), compact(line)
    lit.require(s.count('pc s = value') == 3 and
                f'pc s = value {puts} -> arg s RDI xs -> Invocation value s (xs ++ [10])' in s and
                s.count(f'pc s = value {printf} -> regs (machine s) RAX = W 0 ->') == 2,
                'wrong slot or calling convention')
    lit.require('regs (machine s) RSI = W 1 -> Invocation value s [' in s and
                'arg s RSI sep -> arg s RDX msg -> Invocation value s (pre ++ sep ++ msg ++ [10])' in s,
                'wrong argument or output order')
    lit.require('Exhausted => exhaustText ++ [10] | Accept => acceptText ++ [10]' in l and
                'if X64Words.eqb v (W 1) then [' in l and
                'prefix (tag x) ++ separator (why x) ++ message row ++ [10]' in l, 'wrong line')
    lit.require(values['accept'] == b'accept' and values['exhaust'] == b'exhausted' and
                values['empty'] == b'' and values['colon'] == b': ', 'wrong fixed bytes')

    def arrays(text):
        return [bytes(map(int, x.split(';'))) for x in re.findall(r'\[([0-9;]+)\]', text)]

    _, fmt, one, suffix, _ = arrays(s)
    prefixes = arrays(l.split('Definition lineBytes')[0])
    lit.require(prefixes == [b'declined', b'rejected', b'error'] and fmt == values['ok'] and
                fmt.replace(b'%llu', b'%d') % 1 == one == b'ok 1\n' and
                arrays(l.split('Definition lineBytes')[1].split('Lemma literal_prefix')[0]) ==
                [b'\n', b'\n', one, b'\n'], 'wrong format')
    rows = data(literals)
    lit.require(len(rows) == 160 and rows[0][2] == b'' and suffix == b'%s%s\n', 'wrong rows or suffix')
    for i, (_, _, msg) in enumerate(rows):
        lit.require(b'\x00' not in msg, 'embedded terminator')
        sep = values['colon' if i else 'empty']
        for pre, key in zip(prefixes, ['decline', 'reject', 'error'], strict=True):
            lit.require(pre + suffix == values[key] and
                        values[key] % (sep, msg) == pre + sep + msg + b'\n', 'wrong expansion')


class Output(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.service = lit.SOURCE.with_name('X64OutputService.v').read_text()
        cls.line = lit.SOURCE.with_name('AguaLELFPrintBytes.v').read_text()
        cls.literals = lit.SOURCE.read_text()
        cls.slots = {'puts': {'slot': 2642560}, 'printf': {'slot': 2642472}}

    def test_483_outputs(self):
        check(self.service, self.line, self.literals, self.slots)

    @unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'requires archived ELF')
    def test_elf_and_upstream(self):
        raw = Path(os.environ['X64_CHECKER_ELF']).read_bytes()
        upstream = Path('/workspace/upstream-con-agua')
        reasons = lit.read_pinned(upstream, lit.REASONS)
        generated = lit.render(raw, (upstream / 'main.c').read_bytes(), reasons)
        self.assertEqual(generated, self.literals.encode())
        output = lit.inspect(raw, lit.meta.check_header(lit.meta.extract(raw)['header']),
                             lit.SOURCE.with_name('X64OutputBytes.v').read_text(), reasons)
        check(self.service, self.line, self.literals, output['linkage'])

    def test_wrong_signatures(self):
        for old, new in [('2642560', '2642472'), ('2642472', '2642560'), ('RAX = W 0', 'RAX = W 1'),
                         ('RSI = W 1', 'RSI = W 2'), ('RDX msg', 'RSI msg'), ('sep ++ msg', 'msg ++ sep'),
                         ('49;10', '48;10'), ('37;115', '37;100')]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                check(self.service.replace(old, new, 1), self.line, self.literals, self.slots)

    def test_wrong_lines(self):
        for old, new in [('exhaustText', 'acceptText'), ('49;10', '50;10'), ('100;101;', '101;100;'),
                         ('why x', 'tag x'), ('tag x', 'why x')]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                check(self.service, self.line.replace(old, new, 1), self.literals, self.slots)


if __name__ == '__main__':
    unittest.main()
