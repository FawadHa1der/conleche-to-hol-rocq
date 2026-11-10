/- Reproducible data export from the pinned upstream environment. This is
   an untrusted generator: its output is used as Rocq data, and the actual
   compiler/artifact equations must subsequently be kernel checked. -/
import ConAgua.Checker.ProgI
import ConAgua.Checker.ProgTab
import ConAgua.E2E.Ser
import Lean.Data.Json

open L L.Compiler L.Checker Lean

private def programText (p : L.Prog) : String := Id.run do
  let action : L.E2E.SerM (List String) := p.mapM fun (name, fd) => do
    let body ← L.E2E.serS fd.body
    pure s!"fn {name} {fd.nparams} {fd.nlocals} {body}"
  let (lines, data) := action.run #[]
  let constants := data.toList.zipIdx.map fun (bytes, i) => s!"data {i} {L.E2E.hexOf bytes}"
  return "\n".intercalate (constants ++ lines) ++ "\n"

private def treeJson : NTree → Json
  | .leaf => Json.null
  | .node l k v r => Json.arr #[treeJson l, toJson k, toJson v, treeJson r]

private def tierJson (a : TieredArray) : Json :=
  Json.arr #[toJson a.arr, toJson a.hi]

private def tableJson (t : Tab) : Json := Json.mkObj [
  ("nb", toJson t.nb), ("nw", toJson t.nw),
  ("arrAt", Json.arr ((t.arrAt.map tierJson).toArray)), ("lmap", treeJson t.lmap),
  ("rom", toJson (L.E2E.hexOf t.rom)), ("romLen", toJson t.romLen),
  ("nres", toJson t.nres), ("ng", toJson t.ng),
  ("mins", Json.arr ((t.mins.map fun (a,n) => Json.arr #[toJson a, toJson n]).toArray)),
  ("tbl", match t.tbl with | none => Json.null | some (a,o) => Json.arr #[toJson a, toJson o])]

def main (args : List String) : IO UInt32 := do
  let out := System.FilePath.mk (args.headD "checker-export")
  IO.FS.createDirAll out
  IO.FS.writeFile (out / "checker.prog") (programText checkerProg)
  IO.FS.writeFile (out / "checker-inlined.prog") (programText checkerProgI)
  IO.FS.writeFile (out / "checker-table.json") ((tableJson checkerTab).pretty ++ "\n")
  IO.FS.writeFile (out / "checker-results-tree.json") ((treeJson (L.Compiler.Prog.nrt checkerProgI)).pretty ++ "\n")
  IO.FS.writeFile (out / "checker-stack-tree.json") ((treeJson (L.Compiler.Prog.skt checkerProgI "check")).pretty ++ "\n")
  IO.println s!"exported {checkerProg.length} source functions, {checkerProgI.length} inlined functions; table nb={checkerTab.nb}, nw={checkerTab.nw}, ROM={checkerTab.rom.length}"
  return 0
