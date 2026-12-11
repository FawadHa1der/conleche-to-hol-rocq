"""Embed these pure retained-buffer helpers in the three reviewed consumers."""


def historical_summary_api(pins,buffers):
    need(type(pins)is dict and type(buffers)is dict and set(pins)==set(buffers),'complete summary physical buffers')
    retained={}
    for value in (HISTORICAL_SUMMARY_SOURCE,HISTORICAL_SUMMARY_POLICY):
        need(type(value)is dict and set(value)=={'path','sha256'},'exact summary implementation descriptor')
        path,digest=value['path'],value['sha256']
        need(pins.get(path)==digest,'summary implementation is a physical pin')
        raw=buffers[path]
        need(type(raw)is bytes and len(raw)<=16*2**20 and hashlib.sha256(raw).hexdigest()==digest,'exact bounded retained summary implementation')
        retained[path]=raw
    path=HISTORICAL_SUMMARY_SOURCE['path']
    namespace={'__name__':'_exact_retained_historical_summary_contract','__file__':path}
    exec(compile(retained[path],path,'exec',dont_inherit=True,optimize=0),namespace)
    need(namespace['POLICY_SHA256']==HISTORICAL_SUMMARY_POLICY['sha256'],'summary fixed policy binding')
    return namespace,retained[HISTORICAL_SUMMARY_POLICY['path']]


def historical_summary_sizes(pins,buffers):
    need(type(pins)is dict and type(buffers)is dict and set(pins)<=set(buffers),'complete authenticated summary size subset')
    need(all(type(buffers[path])is bytes for path in pins),'immutable authenticated summary buffers')
    return {path:len(buffers[path])for path in pins}
