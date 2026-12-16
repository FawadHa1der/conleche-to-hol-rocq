from source_only import source_only,app,re,src,diag
def names(chunks):
    seen=set()
    constants=set()
    missing={}
    for u,n,t in chunks:
        plain=src.LITERAL.sub(' ',t)
        bindings=set(src.ml_names(plain))
        quote=src.QUOTED.match(t)
        datatype=src.DATATYPE.match(t)
        if quote and not quote[2].startswith('prove'):
            head=re.match(r'\s*\(?\s*(?:![^.]+\.\s*)*\(?\s*(\w+)\b',quote[3])
            constants.add(head[1])
        if datatype:
            constants.add(datatype[3].split('=')[0].strip())
        unresolved=set(re.findall(r'\bsource_\w+', ' '.join(re.findall(r'`([^`]*)`',t))))-constants
        refs=set(re.findall(r"(?<![\w'.])(?:[A-Z][A-Z_0-9']+|source_\w+|\w+_(?:INDUCT|RECURSION))\b",plain))
        for k in sorted(unresolved|{k for k in refs-seen-bindings if k.startswith(('SOURCE_','source_','Source'))}):
            missing.setdefault(k,(u,n))
        seen.update(bindings)
    return missing
if __name__=='__main__':
    source=source_only()
    for case in app.CASES:
        pre,post,trial,opens=app.select(case,source,source[4].copy())
        print(case,len(pre),len(post),len(trial['prerequisite_exports']),names(pre+post))
        if case=='loop':
            for u,n,t in pre:
                if 'let SOURCE_KNOT_UNARY_FAMILY_MONOTONE =' in t:print(t)
