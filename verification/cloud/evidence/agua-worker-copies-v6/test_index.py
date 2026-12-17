"""Small synthetic trials only."""
import os
from pathlib import Path
import tempfile
import unittest

from check_index import MANIFEST, BASE, validate, check_members, digest, encode


class Synthetic(unittest.TestCase):
    def setUp(self):
        self.key=digest(b'one')
        self.leaf='Fresh.vo'
        self.rows={self.leaf:[self.key,0o600,900,3]}
        self.index=dict(manifest_sha256=MANIFEST,copies={'draft-v1':self.rows})
        self.report=dict(
            review=dict(manifest_sha256=MANIFEST,candidates=1,unique_objects=1,
                        complete_selection_sha256=digest(encode({BASE+'draft-v1/Fresh.vo':self.key})),
                        trials={'draft-v1':dict(candidate_count=1,
                            candidate_map_sha256=digest(encode({self.leaf:self.key})))}),
            sizes=dict(trials={'draft-v1':dict(bytes=3)},matched=1,distinct=1,distinct_bytes=3))

    def test_valid(self):
        self.assertEqual(validate(self.index,self.report),dict(copies=1,distinct=1,bytes=3))

    def test_changed_digest(self):
        self.rows[self.leaf][0]='0'*64
        with self.assertRaisesRegex(ValueError,'different selection'):
            validate(self.index,self.report)

    def test_changed_size(self):
        self.rows[self.leaf][3]=4
        with self.assertRaisesRegex(ValueError,'different size'):
            validate(self.index,self.report)

    def test_extra_path(self):
        self.rows['Other.vo']=self.rows[self.leaf]
        with self.assertRaisesRegex(ValueError,'different selection'):
            validate(self.index,self.report)

    def test_invalid_mode(self):
        self.rows[self.leaf][1]=0o4600
        with self.assertRaisesRegex(ValueError,'invalid cache entry'):
            validate(self.index,self.report)

    def test_member_states(self):
        with tempfile.TemporaryDirectory() as d:
            path=Path(d)/self.leaf
            check_members(d,self.rows,False)
            with self.assertRaisesRegex(ValueError,'missing'):
                check_members(d,self.rows,True)
            path.write_bytes(b'one')
            path.chmod(0o600)
            os.utime(path,ns=(900,900))
            check_members(d,self.rows,True)
            with self.assertRaisesRegex(ValueError,'remaining'):
                check_members(d,self.rows,False)
            os.link(path,Path(d)/'linked')
            with self.assertRaisesRegex(ValueError,'atypical'):
                check_members(d,self.rows,True)


if __name__=='__main__':
    unittest.main()
