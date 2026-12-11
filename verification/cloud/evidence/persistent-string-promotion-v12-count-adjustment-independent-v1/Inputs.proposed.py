class Inputs:
    def __init__(self, snapshot, bound, pins, parser):
        need(type(pins) is dict and 0<len(pins)<=16384, 'finite complete input map')
        for p,h in pins.items():
            ref({'path':p,'sha256':h})
            need(p.startswith(ROOT+'/') or p.startswith('/workspace/.proof-native/') or
                 p.startswith('/workspace/.proof-linux/') or (p==PYTHON and h==PYTHON_SHA), 'finite input path domain')
        self.snapshot,self.bound,self.pins,self.parser=snapshot,bound,pins,parser
        self.buffers={}
    def raw(self, descriptor):
        value=ref(descriptor);p,h=value['path'],value['sha256']
        need(self.pins.get(p)==h, 'read outside exact root input map: '+p)
        if p not in self.buffers:
            raw=self.bound.bind(p,h)
            need(type(raw) is bytes and len(raw)<=256*2**20, 'bounded complete input bytes')
            need(raw==self.snapshot.read(p,h), 'independent full initial reread differs')
            need(hashlib.sha256(raw).hexdigest()==h, 'input hash differs')
            self.buffers[p]=raw
            need(sum(map(len,self.buffers.values()))<=2*2**30, 'total input byte bound')
        return self.buffers[p]
    def doc(self, descriptor): return self.parser(self.raw(descriptor))
    def file(self,path,expected=None):
        p=str(path);h=self.pins.get(p) if expected is None else expected
        self.raw({'path':p,'sha256':h});return h
    def json(self,path,expected=None):
        p=str(path);h=self.pins.get(p) if expected is None else expected
        return self.doc({'path':p,'sha256':h})
    def lines(self,path):
        p=str(path);return iter(self.raw({'path':p,'sha256':self.pins[p]}).decode().splitlines(keepends=True))
    def all(self):
        for p,h in sorted(self.pins.items()): self.raw({'path':p,'sha256':h})