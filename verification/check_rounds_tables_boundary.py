#!/usr/bin/env python3
"""Bind the reviewed rounds-table transcription to exact upstream sources.

This checks source identities and reviewed definition bodies. The Rocq kernel
checks the stated control equations and lookup refinement; this script is not
a cross-language compiler correctness proof. Arrays use their list content,
and serial maps use first-match association lists representing overwrite.
"""
import hashlib
import json
from pathlib import Path
from check_string_iteration_boundary import contains

ROOT = Path(__file__).resolve().parents[1]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
PINS = {
    "upstream-con-leche/ConLeche/Frontend/Rounds.lean": "fc7bbc31a733a6cc0651cb8cd1634977f55416ea4d2c47b963a514a117d8ab87",
    "upstream-con-leche/ConLeche/Verify/Frontend/Rounds.lean": "031e86f1f8f61fa8792ced93abba07286725834b948530907cd2bf96f9ba5be1",
}
MODULES = ["ExportRoundsCounters", "ExportRoundsState", "ExportRoundsRuns", "ExportRoundsFind",
           "ExportRoundsPages", "ExportRoundsInitial", "ExportFindSome", "ExportRoundsRunInvariant",
           "ExportRoundsRank", "ExportRoundsToTable", "ExportRoundsRunLookup", "ExportRoundsTableFold",
           "ExportRoundsTableLookup", "ExportRoundsStateLookup"]


def main():
    for p, h in PINS.items():
        assert sha(ROOT.parent / p) == h, p
    src, proof = [(ROOT.parent / p).read_text() for p in PINS]
    controls = {
        "Ctr.step": """def Ctr.step (c : Ctr) : LineRec → Ctr
          | .name i _ => { c with n := i + 1 }
          | .level i _ => { c with l := i + 1 }
          | .expr i _ => { c with e := i + 1 }
          | _ => c""",
        "Ctr.stepAll": """def Ctr.stepAll (c : Ctr) : List LineRec → Ctr
          | [] => c
          | r :: rs => (c.step r).stepAll rs""",
        "Ctr.fits": """def Ctr.fits (c : Ctr) : LineRec → Bool
          | .name i _ => c.n ≤ i
          | .level i _ => c.l ≤ i
          | .expr i _ => c.e ≤ i
          | _ => true""",
        "Ctr.beq": "def Ctr.beq (a b : Ctr) : Bool := a.n == b.n && a.l == b.l && a.e == b.e",
        "cutLk": """def cutLk (T : Tabs) (c : Ctr) : Lk String where
          name j := match (if j < c.n then T.n j else none) with
            | some n => pure n
            | none => throw s!"undefined name index {j}"
          level j := match (if j < c.l then T.l j else none) with
            | some l => pure l
            | none => throw s!"undefined level index {j}"
          expr j := match (if j < c.e then T.e j else none) with
            | some e => pure e
            | none => throw s!"undefined expr index {j}"
            """,
        "Run.rank": """def Run.rank (x : @& Run) (j : Nat) : Option Nat :=
          if x.i ≤ j ∧ j < x.e then some (x.r + (j - x.i)) else none""",
        "Pages.atRank": """def Pages.atRank (P : @& Pages α) (r : Nat) : Option α :=
          let p := r >>> 12
          if h : p < P.pages.size then P.pages[p][r &&& 4095]? else none""",
        "runFind": """def runFind (rs : @& Array Run) (j lo hi : Nat) : Nat :=
          if lo + 1 < hi then
            let mid := (lo + hi) / 2
            if (rs.getD mid default).i ≤ j then runFind rs j mid hi else runFind rs j lo mid
          else lo
          termination_by hi - lo""",
        "Pages.rank": """def Pages.rank (P : @& Pages α) (j : Nat) : Option Nat :=
          let c := if P.runs.size < 2 then 0 else runFind P.runs j 0 P.runs.size
          if h : c < P.runs.size then P.runs[c].rank j else none""",
        "Pages.get": """def Pages.get (P : @& Pages α) (j : Nat) : Option α :=
          match P.rank j with
          | some r => P.atRank r
          | none => none""",
        "Prior.tabs": "def Prior.tabs (P : Prior) : Tabs := ⟨P.n.get, P.l.get, P.e.get⟩",
        "Prior.init": """def Prior.init : Prior :=
          ⟨⟨#[#[.anonymous]], #[⟨0, 1, 0⟩], 1⟩, ⟨#[#[.zero]], #[⟨0, 1, 0⟩], 1⟩, ⟨#[], #[], 0⟩⟩""",
        "Pages.toTable": """def Pages.toTable (P : Pages α) (cut : Nat) : IdTable α :=
          runsGo 0 {}
          where
          runsGo (k : Nat) (t : IdTable α) : IdTable α :=
            if h : k < P.runs.size then runsGo (k + 1) (runGo P.runs[k] P.runs[k].i t) else t
          termination_by P.runs.size - k
          runGo (x : Run) (j : Nat) (t : IdTable α) : IdTable α :=
            if j < x.e ∧ j < cut then
              runGo x (j + 1) (match P.atRank (x.r + (j - x.i)) with
                | some v => t.insert j v
                | none => t)
            else t
          termination_by x.e - j""",
        "Prior.toState": """def Prior.toState (P : Prior) (c : Ctr) (ds : Array Declaration) : StateD :=
          ⟨P.n.toTable c.n, P.l.toTable c.l, P.e.toTable c.e, ds⟩""",
    }
    for text in controls.values():
        contains(src, text)
    contains(proof, """def findRank (rs : List Run) (j : Nat) : Option Nat := rs.findSome? (·.rank j)""")
    contains(proof, """def RunsOK (rs : List Run) (b n : Nat) : Prop :=
      rs.Pairwise (fun x y => x.e ≤ y.i) ∧ ∀ x ∈ rs, x.i ≤ x.e ∧ x.e ≤ b ∧ x.r + (x.e - x.i) ≤ n""")
    bodies = {
        "ExportRoundsRuns": [
            "Definition rank r j:=if(first r<=?j)&&(j<?ending r)then Some(rankStart r+(j-first r))else None.",
            """Fixpoint findFuel fuel(rs:list Run)j lo hi:=match fuel with
              |0=>lo|S fuel=>if S lo<?hi then let mid:=(lo+hi)/2 in
                if first(nth mid rs default)<=?j then findFuel fuel rs j mid hi else findFuel fuel rs j lo mid
                else lo end.""",
            "Definition runFind rs j lo hi:=findFuel(hi-lo)rs j lo hi."],
        "ExportRoundsPages": [
            """Definition atRank A(p:Pages A)r:=match nth_error(pages p)(Nat.shiftr r 12)with
              |Some page=>nth_error page(Nat.land r 4095)|None=>None end.""",
            """Definition rank A(p:Pages A)j:=
              let c:=if length(runs p)<?2 then 0 else ExportRoundsRuns.runFind(runs p)j 0(length(runs p))in
              match nth_error(runs p)c with Some r=>ExportRoundsRuns.rank r j|None=>None end.""",
            "Definition get A(p:Pages A)j:=match rank A p j with Some r=>atRank A p r|None=>None end."],
        "ExportRoundsToTable": [
            """Definition insert A(p:ExportRoundsPages.Pages A)(r:ExportRoundsRuns.Run)j table:=
              match ExportRoundsPages.atRank A p(ExportRoundsRuns.rankStart r+(j-ExportRoundsRuns.first r))with
              |Some value=>(j,value)::table|None=>table end.""",
            """Fixpoint runFuel A fuel(p:ExportRoundsPages.Pages A)r cut j table:=match fuel with
              |0=>table|S fuel=>if(j<?ExportRoundsRuns.ending r)&&(j<?cut)then
                runFuel A fuel p r cut(S j)(insert A p r j table)else table end.""",
            "Definition runGo A p r cut j table:=runFuel A(ExportRoundsRuns.ending r-j)p r cut j table.",
            """Fixpoint rowsFuel A fuel(p:ExportRoundsPages.Pages A)cut k table:=match fuel with
              |0=>table|S fuel=>if k<?length(ExportRoundsPages.runs p)then
                let r:=nth k(ExportRoundsPages.runs p)ExportRoundsRuns.default in
                rowsFuel A fuel p cut(S k)(runGo A p r cut(ExportRoundsRuns.first r)table)else table end.""",
            "Definition runsGo A p cut k table:=rowsFuel A(length(ExportRoundsPages.runs p)-k)p cut k table.",
            "Definition toTable A p cut:=runsGo A p cut 0[]."],
        "ExportRoundsRunInvariant": [
            r"""Fixpoint Separated rs:Prop:=match rs with
              |[]=>True|r::rs=>Forall(fun next=>ending r<=first next)rs/\Separated rs end.""",
            r"Definition Range bound size r:=first r<=ending r/\ending r<=bound/\rankStart r+(ending r-first r)<=size.",
            r"Definition RunsOK rs bound size:=Separated rs/\Forall(Range bound size)rs."],
    }
    for module, snippets in bodies.items():
        text = (ROOT / "rocq" / (module + ".v")).read_text()
        for snippet in snippets:
            contains(text, snippet)
    print(json.dumps({"status": "passed", "source_files": PINS,
        "complete_source_controls": controls,
        "rocq_sources": {f"rocq/{m}.v": sha(ROOT / "rocq" / f"{m}.v") for m in MODULES},
        "endpoints": ["ExportRoundsCounters.cut_agrees", "ExportRoundsState.apply_list",
            "ExportRoundsRuns.source", "ExportRoundsFind.correct", "ExportRoundsPages.page_index",
            "ExportRoundsRank.rank_eq", "ExportRoundsToTable.run_source", "ExportRoundsToTable.rows_source",
            "ExportRoundsToTable.state_bounded", "ExportRoundsTableLookup.get", "ExportRoundsStateLookup.names",
            "ExportRoundsStateLookup.levels", "ExportRoundsStateLookup.expressions", "ExportRoundsStateLookup.initial"],
        "scope": "Pinned rounds-table counters, cut lookups, binary search, page addressing and measured table-materialization loops. Under the source RunsOK invariant, optimized lookup equals linear run lookup and materialized serial-state lookup equals the counter-cut published page lookup. Increasing successful serial records preserve counter bounds; initial finished tables materialize to the exact initial serial state. This is reviewed source transcription with kernel-checked Rocq equations, using pure array/list and finite-map observations. Page equality, page publication, general round construction, owner protocol, scheduler and native runtime remain separate."}, indent=2))


if __name__ == "__main__":
    main()
