"""Exercise source grouping, query boundaries and timed responses."""
import unittest

import rocq_trailing_queries as check


def example(groups):
    source = b'(* source *)\n'
    log = b''
    for names in groups:
        start = len(source)
        source += b'Print Assumptions\n  ' + b'\n  '.join(q.encode() for q in names) + b'.\n'
        log += check.CLOSED + b'\nChars %d - %d [Print~Assumptions~...] 1.21 secs (1.u,0.s)\n' % (
            start, len(source)-1)
    return source, log


class Queries(unittest.TestCase):
    def test_mixed(self):
        for groups in ([['A.b'], ['C.d']], [['ConLeche.M.A.b', 'ConLeche.M.C.d']]):
            self.assertEqual(len(check.check_log(*example(groups), groups)), len(groups))

    def test_changed_sources(self):
        groups = [['X.a'], ['Y.b']]
        src, log = example(groups)
        for changed in (src + b'Abort.\n', src.replace(b'X.a', b'X.b'), b' ' + src,
                        src.replace(b'\nPrint', b'\n\nPrint'), src.split(b'Y.b')[0]):
            with self.subTest(changed=changed), self.assertRaises(RuntimeError):
                check.check_log(changed, log, groups)
        for wrong in ([], [[]], groups[::-1], [['X.a', 'Y.b']], [['X.a'], ['X.a']]):
            with self.subTest(wrong=wrong), self.assertRaises(RuntimeError):
                check.check_log(src, log, wrong)

    def test_wrong_log(self):
        groups = [['X.a'], ['Y.b']]
        src, log = example(groups)
        for wrong in (b'', log+log, log+b'after\n', b'Axioms:\n'+log,
                      log.replace(check.CLOSED, b'Open', 1),
                      log.replace(b'Chars 13', b'Chars 11'),
                      log.replace(b'[Print~Assumptions~', b'[Print~')):
            with self.subTest(wrong=wrong), self.assertRaises(RuntimeError):
                check.check_log(src, wrong, groups)


if __name__ == '__main__':
    unittest.main()
