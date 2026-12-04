"""Pure ownership extraction for the seven pinned historical HOL exporters.

This recognizes their restricted literal source shape, not arbitrary OCaml.
It associates existing ledger statements with explicitly selected theorem
bindings; it neither proves their conclusions nor rewrites printed names.
"""
import hashlib
import re


def source_array(text, array):
    matches = re.findall(r'^let\s+' + re.escape(array) + r'\s*=\s*\[(.*?)\]\s*;;', text, re.M | re.S)
    if len(matches) != 1:
        raise ValueError('missing or ambiguous exact source export array')
    body = matches[0]
    pattern = r'"([A-Za-z][A-Za-z0-9_\']*)"\s*,\s*([A-Za-z][A-Za-z0-9_\']*)'
    rows = re.findall(pattern, body)
    if not rows or re.sub(r'[\s;()]', '', re.sub(pattern, '', body)):
        raise ValueError('unsupported source export array expression')
    if len({name for name, _ in rows}) != len(rows):
        raise ValueError('duplicate source export label')
    return rows


def producer_arrays(text, variable):
    concat = re.findall(r'^let\s+' + re.escape(variable) + r'\s*=\s*List\.concat\s*\[(.*?)^[ \t]*\][ \t]*(?:;;)?[ \t]*$', text, re.M | re.S)
    direct = re.findall(r'^let\s+' + re.escape(variable) + r'\s*=\s*([A-Z][A-Za-z0-9_]*)\.([a-z][A-Za-z0-9_]*)\s*$', text, re.M)
    if len(concat) == 1 and not direct:
        pattern = r'List\.map\s*\(fun\s*\(name,th\)\s*->\s*\("([A-Z][A-Za-z0-9_]*\.)"\s*\^\s*name,th\)\)\s*([A-Z][A-Za-z0-9_]*)\.([a-z][A-Za-z0-9_]*);'
        rows = re.findall(pattern, concat[0])
        if not rows or re.sub(r'\s', '', re.sub(pattern, '', concat[0])):
            raise ValueError('unsupported qualified historical exporter expression')
        if any(prefix != unit + '.' for prefix, unit, _ in rows):
            raise ValueError('historical printed qualifier differs from source owner')
        return [{'source_unit': unit, 'source_array': array, 'printed_prefix': prefix,
                 'name_format': 'qualified'} for prefix, unit, array in rows]
    if len(direct) == 1 and not concat:
        unit, array = direct[0]
        return [{'source_unit': unit, 'source_array': array, 'printed_prefix': '',
                 'name_format': 'unqualified'}]
    raise ValueError('missing or ambiguous historical export producer binding')


def assign_exports(auditor_text, variable, sources, ledger):
    selections = producer_arrays(auditor_text, variable)
    units = [row['source_unit'] for row in selections]
    if len(set(units)) != len(units) or set(units) != set(sources):
        raise ValueError('historical producer/source ownership set differs')
    expected = []
    for selection in selections:
        unit = selection['source_unit']
        for local_name, binding in source_array(sources[unit], selection['source_array']):
            expected.append({**selection, 'name': selection['printed_prefix'] + local_name,
                             'source_binding': unit + '.' + binding,
                             'local_name': local_name})
    if len({row['name'] for row in expected}) != len(expected):
        raise ValueError('duplicate printed historical export name')
    if [row['name'] for row in ledger] != [row['name'] for row in expected]:
        raise ValueError('ledger names/order do not match historical source producer')
    for index, (row, evidence) in enumerate(zip(expected, ledger)):
        encoded = evidence['conclusion_hex']
        if not isinstance(encoded, str) or not re.fullmatch(r'(?:[0-9a-f]{2})+', encoded):
            raise ValueError('invalid exact ledger conclusion encoding')
        row.update(ledger_index=index,
                   conclusion_sha256=hashlib.sha256(bytes.fromhex(encoded)).hexdigest())
    return expected


def verify_partition(source_rows, ledger, assigned):
    """Require every existing name/conclusion pair once, with its derived owner."""
    expected = [{key: row[key] for key in ('name', 'conclusion_sha256', 'source_unit', 'source_binding', 'name_format', 'ledger_index')}
                for row in assigned]
    actual = []
    for source in source_rows:
        rows = source['exact_export_bindings']
        if source['exact_export_names'] != [r['name'] for r in rows]:
            raise ValueError('source export name list differs from owned binding rows')
        for row in rows:
            if row['source_unit'] != source['unit']:
                raise ValueError('export ownership assigned to wrong source')
            actual.append({key: row[key] for key in expected[0]})
    actual.sort(key=lambda row: row['ledger_index'])
    if actual != expected or len(actual) != len(ledger):
        raise ValueError('source ownership is not an exact ledger partition')
    pairs = [{'name': r['name'], 'conclusion_sha256': hashlib.sha256(bytes.fromhex(r['conclusion_hex'])).hexdigest()} for r in ledger]
    if [{'name': r['name'], 'conclusion_sha256': r['conclusion_sha256']} for r in actual] != pairs:
        raise ValueError('owned export conclusion differs from exact ledger')
