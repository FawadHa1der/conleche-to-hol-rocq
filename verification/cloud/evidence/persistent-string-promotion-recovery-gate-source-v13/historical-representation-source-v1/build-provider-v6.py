"""Source-only reviewed reader/traversal corrections; no payload execution."""
import ast,hashlib
from pathlib import Path
H=Path(__file__).parent;s=(H/'provider.draft05.py').read_text();assert hashlib.sha256(s.encode()).hexdigest()=='473a319bd32806d6c208cf822ac118c1b98c21cd6ac70eac71cfb26091b8bdab'
def rep(old,new):
 global s
 assert s.count(old)==1,old[:100];s=s.replace(old,new)
rep("type(value)is str and 0<len(value)<=4096 and value.startswith('/')and", "type(value)is str and 1<len(value)<=4096 and value.startswith('/')and '\\x00'not in value and '\\\\'not in value and")
rep("total+2*(sys.getsizeof(seen)+sys.getsizeof(stack))<=traversal_limit", "total+2*(sys.getsizeof(seen)+sys.getsizeof(stack))+(len(seen)+1)*sys.getsizeof(sys.maxsize*2+1)<=traversal_limit")
# Returned per-file witness dictionaries were unused by the reviewed map loops.
# Return the already-owned checked SHA; compact coverage and policy retain every
# member/source obligation without unbounded metadata escaping per file visit.
for marker in ("return {'schema':'promotion_v13_historical_member_digest_witness_v1'", "return {'schema':'promotion_v13_historical_whole_digest_witness_v1'"):
 start=s.index(marker);end=s.index('\n        except BaseException:',start)
 s=s[:start]+'return sha256'+s[end:]
rep("self._ready();return HistoricalReader(self,physical_reader)", """self._ready()
        if callable(getattr(physical_reader,'file',None)):return HistoricalReader(self,physical_reader)
        _need(callable(getattr(physical_reader,'bind',None))and callable(getattr(physical_reader,'json',None)),'exact file/json or bound-only reader interface')
        return _BoundHistoricalReader(self,physical_reader)""")
start=s.index('class HistoricalReader:');end=s.index('\ndef create_owner(',start)
s=s[:start]+'''class _HistoricalReaderBase:
    """Only an exact live whole-map scope can construct this historical view."""
    def __init__(self,scope,physical_reader):
        _need(type(scope)is _WholeMapScope,'exact reviewed closed whole-map scope');scope._ready()
        self._scope=scope;self._provider=scope._provider;self._physical=physical_reader
    def _physical_ref(self,path,expected):
        self._scope._ready();path=_path(str(path));owner=self._provider._owner
        expected=expected or owner._pins.get(path);owner._raw({'path':path,'sha256':expected});return path,expected
    def raw(self,value):
        _ref(value);self._physical_ref(value['path'],value['sha256']);return self._physical.raw(value)
    def doc(self,value):
        _ref(value);self._physical_ref(value['path'],value['sha256']);return self._physical.doc(value)
    def read(self,path,expected=None):
        path,expected=self._physical_ref(path,expected);return self._physical.read(path,expected)
    def lines(self,path):
        path,expected=self._physical_ref(path,None);return self._physical.lines(path)
    def json(self,path,expected=None):
        path,expected=self._physical_ref(path,expected);return self._physical.json(path,expected)
    def bind(self,path,expected,**kwargs):
        self._scope._ready();path=_path(str(path))
        if path in self._provider._policy['whole_representations']:
            _need(set(kwargs)<={'retain','gate'}and 'retain'in kwargs and type(kwargs['retain'])is bool and type(kwargs.get('gate',False))is bool,
                  'explicit closed whole bind flags')
            _need(kwargs['retain']is False and kwargs.get('gate',False)is False,'no retained/gate bytes for whole')
            self._scope.file(path,expected);return None
        path,expected=self._physical_ref(path,expected);return self._physical.bind(path,expected,**kwargs)

class HistoricalReader(_HistoricalReaderBase):
    def __init__(self,scope,physical_reader):
        _need(callable(getattr(physical_reader,'file',None)),'physical file reader required')
        super().__init__(scope,physical_reader)
    def file(self,path,expected=None):
        self._scope._ready();path=_path(str(path))
        if path in self._provider._policy['whole_representations']:
            _need(expected is not None,'whole requires explicit exact digest');self._scope.file(path,expected);return expected
        path,expected=self._physical_ref(path,expected);return self._physical.file(path,expected)

class _BoundHistoricalReader(_HistoricalReaderBase):
    def __init__(self,scope,physical_reader):
        _need(not callable(getattr(physical_reader,'file',None))and callable(getattr(physical_reader,'bind',None))and callable(getattr(physical_reader,'json',None)),
              'physical bound-only reader required')
        super().__init__(scope,physical_reader)
''' +s[end:]
ast.parse(s)
with (H/'provider.draft06.py').open('x')as out:out.write(s)
print(hashlib.sha256(s.encode()).hexdigest())
