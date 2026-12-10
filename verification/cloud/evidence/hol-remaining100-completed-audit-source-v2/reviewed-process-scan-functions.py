class GroupScanRefusal(ValueError):
    """Carry the complete rejected finite observation to the outer recorder."""
    def __init__(self, report):
        super().__init__('prior process group present or incomplete/invalid process observation')
        self.report = report

def parse_fresh_proc_stat(name, raw):
    """Pure Linux stat decoder; comm may contain spaces, newlines or ')'."""
    require(type(name) is str and re.fullmatch(r'[1-9][0-9]*', name) is not None,
            'noncanonical process entry PID')
    require(type(raw) is str, 'raw stat must be text')
    payload = raw[:-1] if raw.endswith('\n') else raw
    header, separator, tail = payload.rpartition(') ')
    require(bool(separator), 'missing stat comm delimiter')
    raw_pid, opening, comm = header.partition(' (')
    require(bool(opening) and raw_pid == name, 'raw stat PID differs from process entry')
    fields = tail.split(' ')
    require(len(fields) >= 50, 'incomplete Linux stat fields')
    require(len(fields[0]) == 1 and fields[0] in 'RSDZTtXxKWPI', 'invalid Linux process state')
    require(all(re.fullmatch(r'-?[0-9]+', token) is not None for token in fields[1:]),
            'invalid numeric Linux stat field')
    values = [int(token) for token in fields[1:]]
    require(all(values[index] >= 0 for index in (0,1,2,18)),
            'negative ppid/pgrp/session/start_ticks')
    return {'pid':int(name),'pgrp':values[1],'start_ticks':values[18],
            'state':fields[0],'raw_stat':raw}

def scan_groups(leaders, proc=Path('/proc')):
    groups = {integer(leader['pgrp'],'prior process group',positive=True) for leader in leaders}
    report = {'started_utc':utc(),'groups':sorted(groups),'observations':[],'members':[],'errors':[],'disappeared':[]}
    try:
        entries = list(proc.iterdir())
    except Exception as error:
        entries = []
        report['errors'].append({'pid':None,'entry_name':None,'error':str(error)})
    seen = set()
    for path in entries:
        if not path.name.isdigit():continue
        pid = None
        raw = None
        try:
            require(re.fullmatch(r'[1-9][0-9]*', path.name) is not None, 'noncanonical process entry PID')
            pid = int(path.name)
            require(pid not in seen, 'duplicate process entry PID')
            seen.add(pid)
            raw = (path/'stat').read_text()
            row = parse_fresh_proc_stat(path.name, raw)
            report['observations'].append(row)
            if row['pgrp'] in groups:report['members'].append(row)
        except (FileNotFoundError,ProcessLookupError):report['disappeared'].append(pid)
        except Exception as error:report['errors'].append({'pid':pid,'entry_name':path.name,'error':str(error),
            'raw_stat':raw if type(raw) is str else None,'raw_type':type(raw).__name__})
    report['finished_utc']=utc()
    if report['members'] or report['errors'] or report['disappeared'] or not report['observations']:
        raise GroupScanRefusal(report)
    return report
