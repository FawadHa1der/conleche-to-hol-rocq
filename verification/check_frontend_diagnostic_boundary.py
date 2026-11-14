#!/usr/bin/env python3
"""Check exact frontend diagnostic templates against the pinned source.

Character-list name and string rendering supplies dynamic arguments. Native
String iteration and the full driver remain separate proof obligations.
"""
import json
import re
from pathlib import Path
from check_scan_error_render_boundary import ROOT, SOURCE_PINS, sha, compact

RULES = [
    ("DuplicateConstructor", "duplicate constructor name in an inductive type's ctors", {}),
    ("ConstructorCount listed records", "the inductive block lists {flat.length} constructors and carries {cts.length} constructor records", {"flat.length":"number listed", "cts.length":"number records"}),
    ("MissingConstructor n", "No such constructor {n}", {"n":"name n"}),
    ("ConstructorIndex n owner actual expected", "constructor {n} declares cidx {ci}; it is constructor {j} of {T}", {"n":"name n","ci":"number actual","j":"number expected","T":"name owner"}),
    ("ConstructorOwner n actual expected", "constructor {n} declares induct {iwn}; it is a constructor of {T}", {"n":"name n","iwn":"name actual","T":"name expected"}),
    ("ConstructorFields n fields params telescope", "constructor {n} declares {c.numFields} fields at {nPd} parameters; its type has {indPiTeleLen cty} binders", {"n":"name n","c.numFields":"number fields","nPd":"number params","indPiTeleLen cty":"number telescope"}),
    ("RecursorParameters n actual expected", "recursor {rn} declares {r.numParams} parameters; the block declares {nPd}", {"rn":"name n","r.numParams":"number actual","nPd":"number expected"}),
    ("RecursorMotives n actual expected", "recursor {rn} declares {r.numMotives} motives; the block has {nTypes} inductive types", {"rn":"name n","r.numMotives":"number actual","nTypes":"number expected"}),
    ("RecursorMinors n actual expected", "recursor {rn} declares {r.numMinors} minor premises; the block has {nCtors} constructors", {"rn":"name n","r.numMinors":"number actual","nCtors":"number expected"}),
    ("RecursorK n actual expected", 'recursor {rn} declares k := {r.k}; the generated recursor of this block is{if kE then "" else " not"} K-like', {"rn":"name n","r.k":"boolean actual",'if kE then "" else " not"':'(if expected then[]else text(" not"%string))'}),
    ("RecursorIndices n owner actual expected params", "recursor {rn} declares {r.numIndices} indices; {T} has {n - nPd} at {nPd} parameters", {"rn":"name n","r.numIndices":"number actual","T":"name owner","n - nPd":"number expected","nPd":"number params"}),
]


def render_template(template, fields):
    result = []
    for part in re.split(r"(\{[^{}]*\})", template):
        if not part:
            continue
        if part.startswith("{"):
            result.append(fields[part[1:-1]])
        else:
            result.append("text(" + json.dumps(part, ensure_ascii=False) + "%string)")
    return "++".join(result)


def definition(text, name):
    return re.search(r"Definition " + name + r"\b(.*?)\.\n", text, re.S).group(1)


def main():
    p = ROOT.parent / "upstream-con-leche/ConLeche/Frontend/ExportC.lean"
    assert sha(p) == SOURCE_PINS["ConLeche/Frontend/ExportC.lean"]
    source = re.sub(r"\\\n *", "", p.read_text())
    model = (ROOT / "rocq/ExportDiagnosticRender.v").read_text()
    expected = []
    for pattern, template, fields in RULES:
        assert template in source, pattern
        expected.append("|ExportC." + pattern + "=>" + render_template(template, fields))
    assert compact(definition(model, "invalid")) == compact(" e:=match e with " + "\n".join(expected) + " end")
    for sentence in ["undefined name index {i}", "undefined level index {i}", "undefined expr index {i}", "{what} index {i} is already bound", "unknown quotient kind {Display.str k}", "unsafe axiom", "unsafe opaque declaration", "unsafe inductive declaration", "definition with safety {Display.str s}", "inductive block whose type records disagree on numParams", "an input of {USize.size} bytes or more"]:
        assert sentence in source, sentence
    definitions = {
        "tableUndefined": ' t:=match t with |ExportC.Names=>text("name"%string)|ExportC.Levels=>text("level"%string)|ExportC.Expressions=>text("expr"%string)end',
        "tableRebound": ' t:=match t with |ExportC.Names=>text("name"%string)|ExportC.Levels=>text("level"%string)|ExportC.Expressions=>text("expression"%string)end',
        "parseError": ''' e:option(list nat):=match e with
 |ExportC.Undefined t i=>Some(text("undefined "%string)++tableUndefined t++text(" index "%string)++number i)
 |ExportC.Rebound t i=>Some(tableRebound t++text(" index "%string)++number i++text(" is already bound"%string))
 |ExportC.UnknownQuotient k=>Some(text("unknown quotient kind "%string)++quoted k)
 |ExportC.InvalidStringLiteral=>None end''',
        "declined": ''' e:=match e with
 |ExportC.UnsafeAxiom=>text("unsafe axiom"%string)
 |ExportC.UnsafeOpaque=>text("unsafe opaque declaration"%string)
 |ExportC.UnsafeInductive=>text("unsafe inductive declaration"%string)
 |ExportC.DefinitionSafety s=>text("definition with safety "%string)++quoted s
 |ExportC.DisagreeingParameters=>text("inductive block whose type records disagree on numParams"%string)end''',
        "quoted": ' b:=DisplayEscape.str(DisplayName.characters b)',
        "boolean": ' (b:bool):=if b then text("true"%string)else text("false"%string)',
        "showError": ''' d:=(match class d with
 |ExportLocated.Internal=>text("internal error: "%string)
 |ExportLocated.Invalid=>text("invalid: "%string)
 |ExportLocated.Declined=>text("not implemented yet: "%string)end)++message d''',
    }
    for name, body in definitions.items():
        assert compact(definition(model, name)) == compact(body), name
    core = ROOT.parent / "upstream-con-leche/ConLeche/Kernel/Core.lean"
    export = ROOT.parent / "upstream-con-leche/ConLeche/Frontend/Export.lean"
    assert sha(core) == "d619e0f34e2356fe7bf52211603b441521304fd6f0bfd65ada93fb25d3518264"
    assert sha(export) == "656ce5b479f0991a2e348d9bee1a61809365fd2db45b8d966659158b9f9273e8"
    for line in ['| .notImplemented what => s!"not implemented yet: {what}"', '| .invalid msg => s!"invalid: {msg}"', '| .internal msg => s!"internal error: {msg}"']:
        assert line in core.read_text(), line
    for line in ['| .declined what => .notImplemented what', '| .invalid what => .invalid what']:
        assert line in export.read_text(), line
    assert "|ExportC.InvalidStringLiteral=>None" in model
    print(json.dumps({"status":"passed", "source_files": {str(p.relative_to(ROOT.parent)):sha(p), str(core.relative_to(ROOT.parent)):sha(core), str(export.relative_to(ROOT.parent)):sha(export)},
                      "invalid_reason_templates":len(RULES), "definitions":list(definitions),
                      "rocq_sources":{n:sha(ROOT/n) for n in ["rocq/ExportDiagnosticRender.v", "rocq/ExportStringValidity.v"]},
                      "endpoints":["ExportDiagnosticRender.classification", "ExportDiagnosticRender.line_number", "ExportDiagnosticRender.scanned_error", "ExportStringValidity.literal_apply_no_invalid_string"],
                      "scope":"Exact source frontend diagnostic templates, source failure classes, line numbers and CheckError prefixes. Dynamic names/strings use the character-list display models; native String storage/iteration and complete driver behavior remain separate. The absent source message for the port-only InvalidStringLiteral case is explicit; actual scanned-literal reconstruction is proved unable to reach it."}, indent=2))


if __name__ == "__main__":
    main()
