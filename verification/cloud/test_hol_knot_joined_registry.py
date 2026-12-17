"""Offline registry regression from the published 715 archive to all tail plans.

Read the approved predecessor result in memory. Validate the downstream names
and byte-for-byte controls against independent source recipes. No proof runs,
live build files, runtime receipts, or proof credit for this source test.
"""
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import subprocess
import tarfile
import unittest
from unittest.mock import patch

import hol_knot_joined as joined

CLOUD = joined.CLOUD
ARCHIVE = CLOUD/'evidence/hol-rows-568-715-v3/build.tar.zst'
ARCHIVE_PIN = '9cd77d927f972692474b05536f8d07fbda969e29f3008f78aa9287832f0c12c9'
RESULT_PIN = '2ccf0a4f2f74b9090a6226f0c29f436783bd02f9f6f00b2618803b7ff1c8713c'
split = joined.previous
history = split.previous
decoder = history.previous


def registry715():
    """Only read the authenticated result. Never extract any archive paths."""
    if joined.sha(ARCHIVE) != ARCHIVE_PIN:
        raise ValueError('changed replay archive')
    records = []
    with subprocess.Popen(['zstd','-dc',str(ARCHIVE)],stdout=subprocess.PIPE) as proc:
        with tarfile.open(fileobj=proc.stdout,mode='r|',bufsize=512*1024) as archive:
            for member in archive:
                if member.name.endswith('/knot-result.json'):
                    if not member.isfile() or member.size != 1587811:
                        raise ValueError('unexpected result entry')
                    records.append(archive.extractfile(member).read())
        if proc.wait():
            raise ValueError('could not read predecessor archive')
    result, = records
    if sha256(result).hexdigest() != RESULT_PIN or decoder.RESULT715 != RESULT_PIN:
        raise ValueError('different 715 result')
    data = json.loads(result)
    return data['baseline_units']+data['loaded_units']


def reviewers():
    path = CLOUD/'evidence/hol-rows-1351-1417-v1/review.py'
    spec = importlib.util.spec_from_file_location('_joined_offline_registry',path)
    module = importlib.util.module_from_spec(spec)
    exec(compile(path.read_bytes(),str(path),"exec"),vars(module))
    return module


class Registry(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.r = reviewers()
        cls.prior = registry715()
        cls.decode = decoder.selection(cls.prior,{},1001)
        cls.after_decoder = cls.prior+cls.decode[2]
        cls.restore = history.selection(cls.after_decoder,{})
        cls.after_history = cls.after_decoder+cls.restore[2]

    def compare(self,actual,independent,segment):
        plan,files,units,opens = actual
        model,expected,order,visibility,continuation = independent
        self.assertEqual(expected.pop('knot-plan.json'),self.r.encoded(plan))
        self.assertEqual((model,order,visibility),(plan,units,opens))
        self.assertEqual(files.keys(),expected.keys())
        for key,value in files.items():
            self.assertEqual(value,expected[key])
        self.assertEqual(segment.continuation(plan,units),continuation)

    def test_real_irun_collision(self):
        self.assertEqual([len(self.prior),len(self.after_decoder),len(self.after_history)],[1165,1453,1586])
        self.assertEqual(self.prior[-2:],['Native_irun_export_audit','Native_irun_end'])
        self.assertEqual(self.after_history[1163:1165],self.prior[-2:])
        with self.assertRaisesRegex(ValueError,'duplicate segment unit'):
            split.split.extension(self.after_history,{})

    def test_missing_shifted_or_repeated_pair(self):
        full = self.after_history
        corrupt = [full[:1163]+full[1165:],full[:1163]+full[1164:],full[:1164]+full[1165:]]
        for i,j in ((1163,1164),(1164,1165),(1163,1162)):
            bad = full.copy()
            bad[i],bad[j] = bad[j],bad[i]
            corrupt.append(bad)
        corrupt += [[name]+full[1:] for name in split.IRUN_PAIR]
        for prior in corrupt:
            with self.assertRaises(ValueError):
                split.selection(prior,{})

    def test_staged_sources_and_full_registry(self):
        r = self.r
        self.compare(self.decode,r.history.prior_checker().controls.recipe(self.prior),joined.decoder)
        self.compare(self.restore,r.history.h.recipe(self.after_decoder),joined.history)
        prior = self.after_history.copy()
        inputs = {}
        with patch.object(split.split,'registry',wraps=split.split.registry) as registry, \
             patch.object(split.irun.sources,'select',wraps=split.irun.sources.select) as select:
            result = split.selection(prior,inputs)
            plan,files,units,opens = result
            registry.assert_called_with(prior,plan,units)
            select.assert_called_with(1129,1350,prior,inputs)
        self.assertEqual(prior,self.after_history)
        self.assertEqual(len(units),225)
        self.assertTrue(set(split.IRUN_PAIR).isdisjoint(units))
        self.assertFalse(any(name.lower()+'.ml' in files for name in split.IRUN_PAIR))
        self.assertTrue(set(split.IRUN_PAIR).isdisjoint(u for v in opens.values() for u in v))
        self.compare(result,r.previous.s.recipe(prior),split.split)
        short = {}
        self.assertEqual(split.selection(split.preview_prior(),short),result)
        self.assertEqual(inputs,short)
        prior = prior+units
        self.assertEqual(len(prior),1811)
        terms = r.checker_pins()[2]
        model,expected,groups,boot,_ = r.recipe(prior,terms,live=True)
        plan,files,units,opens = joined.selection(prior,{})
        self.assertEqual(expected.pop('knot-plan.json'),r.encoded(plan))
        self.assertEqual(model,plan)
        self.assertEqual(files,expected)
        self.assertEqual(units,[u for group,_ in groups for u in group])
        self.assertEqual(opens,{u:v for _,items in groups for u,v in items.items()})
        self.assertEqual(joined.continuation(plan,units),boot)
        self.assertEqual(len(prior+units),1887)
        self.assertEqual(len(set(prior+units)),1887)
        self.assertEqual((prior+units)[1163:1165],list(split.IRUN_PAIR))


if __name__ == '__main__':
    unittest.main()
