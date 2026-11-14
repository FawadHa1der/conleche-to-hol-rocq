#!/usr/bin/env python3
"""Verify pure byte-backed diagnostic interpolation against pinned templates."""
import contextlib
import hashlib
import io
import json
from pathlib import Path
import check_frontend_diagnostic_boundary as frontend
import check_display_storage_boundary as storage
from check_string_iteration_boundary import contains

ROOT = Path(__file__).resolve().parents[1]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()


def checked_report(check):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        check()
    report = json.loads(out.getvalue())
    assert report["status"] == "passed"
    return report


def main():
    source = checked_report(frontend.main)
    library = checked_report(storage.main)
    original = (ROOT / "rocq/ExportDiagnosticRender.v").read_text()
    templates = (ROOT / "rocq/DisplayMessageTemplates.v").read_text()
    names = ["boolean", "tableUndefined", "tableRebound", "parseError", "declined", "invalid"]
    for name in names:
        expected = frontend.definition(original, name)
        expected = expected.replace("option(list nat)", "option DisplayMessage.Term")
        expected = expected.replace("then[]else", "then text(EmptyString)else")
        assert frontend.compact(frontend.definition(templates, name)) == frontend.compact(expected), name
    for name, target in [("text", "Text"), ("number", "Number"), ("name", "Name"), ("quoted", "Quoted")]:
        contains(templates, f"Definition {name}:=DisplayMessage.{target}.")
    contains(templates, 'Local Infix "++" := DisplayMessage.Append (at level 60,right associativity).')
    message = (ROOT / "rocq/DisplayMessage.v").read_text()
    contains(message, """Fixpoint bytes t:option(list nat):=match t with
     |Text s=>Some(StringStorage.Encoded(ScanTypes.bytes s))
     |Number n=>Some(ScanDecimalRender.reprBytes n)
     |Name n=>DisplayByteName.render n|Quoted s=>DisplayByteStorage.str s
     |Append lhs rhs=>match bytes lhs,bytes rhs with
       |Some l,Some r=>Some(l++r)|_,_=>None end end.""")
    failures = (ROOT / "rocq/DisplayFailureMessages.v").read_text()
    contains(failures, """Definition scan tag offset:=DisplayMessage.Append(DisplayMessage.Text(ScanErrorRender.describe tag))
      (DisplayMessage.Append(DisplayMessage.Text(" (byte "%string))
      (DisplayMessage.Append(DisplayMessage.Number offset)(DisplayMessage.Text(")"%string)))).""")
    contains(failures, """Definition show f:=DisplayMessage.Append
      (DisplayMessage.Text(match class f with
      |ExportLocated.Internal=>"internal error: "%string
      |ExportLocated.Invalid=>"invalid: "%string
      |ExportLocated.Declined=>"not implemented yet: "%string end))(body f).""")
    modules = ["ExportErrorData", "ExportErrorNames", "ExportErrorReconstruction", "ExportFastErrorData",
               "DisplayMessage", "DisplayMessageTemplates", "DisplayFailureMessages", "ExportByteDiagnostic", "ExportByteObservations"]
    print(json.dumps({
        "status": "passed", "source_files": source["source_files"], "library_versions": library["versions"],
        "templates": names, "dependencies": {**source["rocq_sources"], **library["rocq_sources"]},
        "rocq_sources": {f"rocq/{m}.v": sha(ROOT / "rocq" / f"{m}.v") for m in modules},
        "endpoints": ["ExportErrorReconstruction.apply_line", "ExportFastErrorData.failure",
                      "DisplayMessage.encoded", "DisplayMessage.storage", "DisplayFailureMessages.rendered_source",
                      "DisplayFailureMessages.rendered_valid", "ExportByteDiagnostic.failure_output", "ExportByteObservations.chunks_bytes"],
        "scope": "All actual Fast-parser failures have exact source diagnostic class/line and complete UTF8 message/output bytes. Dynamic name and quoted-string validity follows from actual guarded execution on byte-bounded input, including every inductive metadata error. Byte-backed interpolation uses the pinned pure String operations and agrees with the complete source templates. Native extern/compiler, allocation and OS output execution remain separate.",
    }, indent=2))


if __name__ == "__main__":
    main()
