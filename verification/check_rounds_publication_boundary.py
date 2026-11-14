#!/usr/bin/env python3
"""Check the identity of reviewed completed-window and published-table definitions.

Pure arrays are represented by list content. The source bodies below were
reviewed against the corresponding Rocq definitions; the kernel checks their
control and refinement theorems. This is not a cross-language compiler proof.
"""
import hashlib
import json
from pathlib import Path
from check_string_iteration_boundary import contains
ROOT = Path(__file__).resolve().parents[1]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
PINS = {'upstream-con-leche/ConLeche/Frontend/RoundsWork.lean': 'b00c145b937629de43bedacffea8bf6766553e182aef19c098ce9393cadb7ff7',
 'upstream-con-leche/ConLeche/Verify/Frontend/Rounds.lean': '031e86f1f8f61fa8792ced93abba07286725834b948530907cd2bf96f9ba5be1',
 'upstream-con-leche/ConLeche/Verify/Frontend/RoundsWork.lean': 'e2ac87bae33f74aeb0c57c0bdf7f38c37ec12f7da78bf940e54db65abefd5b88'}
MODULES = ['ExportRoundsWindowRuns',
 'ExportRoundsWindowRanks',
 'ExportRoundsPageLookup',
 'ExportRoundsPageArithmetic',
 'ExportRoundsPageSplice',
 'ExportRoundsPublishedPages',
 'ExportRoundsSegmentMonotone',
 'ExportRoundsSegmentInvariant',
 'ExportRoundsPublishedInvariant',
 'ExportRoundsWindowClaim',
 'ExportRoundsRankBounds',
 'ExportRoundsPublishedOutside',
 'ExportRoundsPublishedSlots',
 'ExportRoundsPublishedLookup',
 'ExportRoundsPublishedInputs']
SOURCE_CONTROLS = {'upstream-con-leche/ConLeche/Frontend/RoundsWork.lean': {'winRunsGo': 'def winRunsGo (ks : @& Array Keys) '
                                                                       '(st : @& Array Nat) (c : Nat) (acc : '
                                                                       'Array Run) :\n'
                                                                       '    Array Run :=\n'
                                                                       '  if h : c < ks.size then winRunsGo '
                                                                       'ks st (c + 1) (keysRuns ks[c] '
                                                                       '(st.getD c 0) acc) else acc\n'
                                                                       'termination_by ks.size - c',
                                                          'Pages.after': 'def Pages.after (P : Pages α) (s : '
                                                                         'Seg α) (news : Array (Array α)) : '
                                                                         'Pages α :=\n'
                                                                         '  let st := rstarts s.keys P.n\n'
                                                                         '  ⟨P.pages.extract 0 (P.n / 4096) '
                                                                         '++ news, winRunsGo s.keys st 0 '
                                                                         'P.runs,\n'
                                                                         '   st.getD s.keys.size 0⟩'},
 'upstream-con-leche/ConLeche/Verify/Frontend/Rounds.lean': {'winClaim': 'def winClaim (ks : Array Keys) (st '
                                                                         ': Array Nat) (j c : Nat) : Option '
                                                                         'Nat :=\n'
                                                                         '  if h : c < ks.size then '
                                                                         '((ks[c].idx j).map (st.getD c 0 + '
                                                                         '·)).or (winClaim ks st j (c + 1))\n'
                                                                         '  else none\n'
                                                                         'termination_by ks.size - c',
                                                             'Pages.Inv': 'structure Pages.Inv (P : Pages α) '
                                                                          '(b : Nat) : Prop where\n'
                                                                          '  runs : RunsOK P.runs.toList b '
                                                                          'P.n\n'
                                                                          '  full : ∀ r, r < P.n → (P.atRank '
                                                                          'r).isSome\n'
                                                                          '  cover : P.n / 4096 ≤ '
                                                                          'P.pages.size',
                                                             'SegOK': 'structure SegOK (s : Seg α) (lo hi : '
                                                                      'Nat) : Prop where\n'
                                                                      '  tabs : s.tabs.size = s.keys.size\n'
                                                                      '  mono : s.mono\n'
                                                                      '  lo : s.starts.getD 0 0 = lo\n'
                                                                      '  hi : s.starts.getD s.keys.size 0 = '
                                                                      'hi\n'
                                                                      '  keys : ∀ c (h : c < s.keys.size), ∃ '
                                                                      'l, s.keys[c].Rep l ∧ Incr l ∧\n'
                                                                      '    ∀ k, k < s.keys[c].cnt → '
                                                                      's.starts.getD c 0 ≤ s.keys[c].keyOf k '
                                                                      '∧\n'
                                                                      '      s.keys[c].keyOf k < '
                                                                      's.starts.getD (c + 1) 0\n'
                                                                      '  full : ∀ c (h : c < s.keys.size) k, '
                                                                      'k < s.keys[c].cnt → (s.getAt c '
                                                                      'k).isSome'},
 'upstream-con-leche/ConLeche/Verify/Frontend/RoundsWork.lean': {'Seg.mono': 'def Seg.mono (s : Seg α) : '
                                                                             'Prop :=\n'
                                                                             '  ∀ c, c < s.tabs.size → '
                                                                             's.starts.getD c 0 ≤ '
                                                                             's.starts.getD (c + 1) 0',
                                                                 'pageView': 'def pageView (P : Pages α) (s '
                                                                             ': Seg α) (lo hi j : Nat) : '
                                                                             'Option α :=\n'
                                                                             '  if j < lo then P.get j else '
                                                                             'if j < hi then s.get j else '
                                                                             'none'}}
ROCQ_CONTROLS = {'ExportRoundsWindowRuns': ['Fixpoint fuel steps ks st c acc:=match steps with\n'
                            ' |0=>acc|S steps=>if c<?length ks then\n'
                            '   fuel steps ks st(S c)(ExportRoundsKeyRuns.keysRuns(nth c ks '
                            'ExportRoundsKeys.default)(nth c st 0)acc)else acc end.',
                            'Definition go ks st c acc:=fuel(length ks-c)ks st c acc.',
                            'Fixpoint claimFuel steps ks st j c:=match steps with\n'
                            ' |0=>None|S steps=>if c<?length ks then\n'
                            '   ExportRoundsPushRun.orElse _ (ExportRoundsKeyRanks.from(nth c ks '
                            'ExportRoundsKeys.default)(nth c st 0)j 0)\n'
                            '    (claimFuel steps ks st j(S c))else None end.',
                            'Definition claim ks st j c:=claimFuel(length ks-c)ks st j c.'],
 'ExportRoundsWindowRanks': ['Definition Geometry ks(bound:nat->nat):=forall c,c<length ks->exists values,\n'
                             ' ExportRoundsKeysRep.Rep(nth c ks '
                             'ExportRoundsKeys.default)values/\\ExportRoundsKeysFind.Strict values/\\\n'
                             ' forall i,i<ExportRoundsKeys.count(nth c ks ExportRoundsKeys.default)->\n'
                             ' bound c<=ExportRoundsKeys.keyOf(nth c ks ExportRoundsKeys.default)i<bound(S '
                             'c).',
                             'Definition RankSteps ks st:=forall c,c<length ks->nth(S c)st 0=nth c st '
                             '0+ExportRoundsKeys.count(nth c ks ExportRoundsKeys.default).'],
 'ExportRoundsPageSplice': ['Definition lookup A(rows:list(list A))r:=match nth_error rows(r/4096)with\n'
                            ' |Some page=>nth_error page(r mod 4096)|None=>None end.',
                            'Definition splice A(prior:ExportRoundsPages.Pages A)lo '
                            'news:=firstn(lo/4096)(ExportRoundsPages.pages prior)++news.'],
 'ExportRoundsPublishedPages': ['Definition Inv A(prior:ExportRoundsPages.Pages A)bound:=\n'
                                ' ExportRoundsRunInvariant.RunsOK(ExportRoundsPages.runs '
                                'prior)bound(ExportRoundsPages.count prior)/\\\n'
                                ' (forall j,j<ExportRoundsPages.count prior->exists '
                                'value,ExportRoundsPages.atRank A prior j=Some value)/\\\n'
                                ' ExportRoundsPages.count prior/4096<=length(ExportRoundsPages.pages prior).',
                                'Definition after A(prior:ExportRoundsPages.Pages '
                                'A)(s:ExportRoundsSegment.Seg A)news:=\n'
                                ' let st:=ExportRoundsRankStarts.starts(ExportRoundsSegment.keys '
                                's)(ExportRoundsPages.count prior)in\n'
                                ' ExportRoundsPages.mkPages A\n'
                                ' (firstn(ExportRoundsPages.count prior/4096)(ExportRoundsPages.pages '
                                'prior)++news)\n'
                                ' (ExportRoundsWindowRuns.go(ExportRoundsSegment.keys s)st '
                                '0(ExportRoundsPages.runs prior))\n'
                                ' (nth(length(ExportRoundsSegment.keys s))st 0).',
                                'Definition newPages A default prior s:=\n'
                                ' let lo:=ExportRoundsPages.count prior in let hi:=ExportRoundsByRank.rEnd A '
                                's lo in\n'
                                ' ExportRoundsPageSlices.pagesSlice A default '
                                'prior(ExportRoundsByRank.byRank A s lo)lo hi(lo/4096)((hi+4095)/4096).'],
 'ExportRoundsSegmentMonotone': ['Definition Mono A(s:Seg A):=forall c,c<length(tabs s)->nth c(starts '
                                 's)0<=nth(S c)(starts s)0.'],
 'ExportRoundsSegmentInvariant': ['Record SegOK A(s:ExportRoundsSegment.Seg A)lo hi:Prop:=mkSegOK{\n'
                                  ' tables:length(ExportRoundsSegment.tabs '
                                  's)=length(ExportRoundsSegment.keys s);\n'
                                  ' monotone:ExportRoundsSegmentMonotone.Mono A s;\n'
                                  ' low:nth 0(ExportRoundsSegment.starts s)0=lo;\n'
                                  ' high:nth(length(ExportRoundsSegment.keys s))(ExportRoundsSegment.starts '
                                  's)0=hi;\n'
                                  ' keys:ExportRoundsWindowRanks.Geometry(ExportRoundsSegment.keys s)(fun '
                                  'c=>nth c(ExportRoundsSegment.starts s)0);\n'
                                  ' full:forall c,c<length(ExportRoundsSegment.keys s)->forall '
                                  'k,k<ExportRoundsKeys.count(nth c(ExportRoundsSegment.keys '
                                  's)ExportRoundsKeys.default)->\n'
                                  '  exists value,ExportRoundsSegment.getAt A s c k=Some value}.'],
 'ExportRoundsPublishedLookup': ['Definition pageView A prior s lo hi j:=if j<?lo then ExportRoundsPages.get '
                                 'A prior j else if j<?hi then ExportRoundsSegment.get A s j else None.']}
def main():
    for p, h in PINS.items():
        assert sha(ROOT.parent / p) == h, p
    for file, bodies in SOURCE_CONTROLS.items():
        source = (ROOT.parent / file).read_text()
        for body in bodies.values():
            contains(source, body)
    for module, bodies in ROCQ_CONTROLS.items():
        text = (ROOT / "rocq" / (module + ".v")).read_text()
        for body in bodies:
            contains(text, body)
    print(json.dumps({"status": "passed", "source_files": PINS,
        "complete_source_controls": SOURCE_CONTROLS,
        "rocq_sources": {f"rocq/{m}.v": sha(ROOT / "rocq" / f"{m}.v") for m in MODULES},
        "endpoints": ["ExportRoundsWindowRuns.source", "ExportRoundsWindowRanks.spec", "ExportRoundsPageSplice.get",
            "ExportRoundsSegmentMonotone.get_holds", "ExportRoundsPublishedPages.at_rank", "ExportRoundsPublishedInvariant.invariant",
            "ExportRoundsPublishedLookup.spec", "ExportRoundsPublishedInputs.source_spec", "ExportRoundsPublishedInputs.owner_spec"],
        "scope": "Complete actual Pages.after publication preserves source RunsOK, populated ranks and page coverage, and its index lookup equals the prior/window/counter view. Exact source SegOK is used, including getD monotonicity without an extra physical starts-array length premise. Window run construction and page splicing are checked for empty/gappy runs and partial pages. The exact source page-count/entry premises imply the concrete page builder; positive-owner finSlice joins discharge them directly. This is reviewed pure-array/list source transcription with kernel-checked Rocq equations and semantic refinement. Building SegOK from actual round execution, global owner protocol, native IO/scheduler/compiler/extern execution and whole x64 acceptance remain separate."}, indent=2))

if __name__ == "__main__":
    main()
