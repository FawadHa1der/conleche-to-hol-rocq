from static_terms import *
from pathlib import Path
H=HERE.parents[3]/'hol-light'
require((H.parent/'verification/cloud/hol-anyfuel-row-tag-source-plan-v2.json').is_file(),'checkout root')
def quote(q):
    t=parse(q)
    infer=Infer();infer.check(t)
    return infer,t
def getunit(unit):
    p=H/(unit.lower()+'.ml')
    if not p.exists():p=HERE/p.name
    return p.read_text()
def statement(unit,name):
    out=re.findall('let '+name+r' = prove\s*\(\s*\x60([^\x60]+)\x60',getunit(unit))
    require(len(out)==1,name+' '+unit)
    return out[0]
def specialization(name,q,args):
    a,r=quote(q)
    names,_=strip(r,'!')
    require(len(args)==len(names),name+' arity')
    for x,(binder,ty),v in zip(names,a.bindings[:len(names)],args,strict=True):
        require(x==binder,name+' binder')
        arg=Infer();at=arg.check(parse(v),False)
        require(at==a.norm(ty),name+' '+x+' '+v+' expected '+str(a.norm(ty))[:70]+' got '+str(at)[:65])
    return expand(strip(r,'!')[1],dict(zip(names,map(expand,map(parse,args)))))
def calls(unit,body):
    owners=re.findall(r'^open (\w+);;',body,re.M)+[unit]
    found=[]
    for argtext,name in re.findall(r'MP_TAC\(SPECL\[(.*?)\]\s*([A-Z0-9_]+)\)',body,re.S):
        refs=[]
        for mod in owners:
            if 'let '+name+' = prove' in getunit(mod):refs.append(statement(mod,name))
        require(len(refs)==1,name+' refs='+str(len(refs)))
        args=re.findall(r'\x60([^\x60]+)\x60',argtext)
        out=specialization(name,refs[0],args)
        found.append((name,args,out))
    return found
if __name__=='__main__':
    for f in sorted(HERE.glob('*.ml')):
        body=f.read_text()
        for name,args,x in calls(f.stem,body):print(name,len(args))
