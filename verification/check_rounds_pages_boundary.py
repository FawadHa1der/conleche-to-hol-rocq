#!/usr/bin/env python3
"""Check the identity of reviewed rank-view, page-builder and owner-slice definitions.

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
MODULES = ['ExportRoundsRankStarts',
 'ExportRoundsSegmentHeld',
 'ExportRoundsByRank',
 'ExportRoundsAdvance',
 'ExportRoundsPageBuild',
 'ExportRoundsPageMeaning',
 'ExportRoundsPageSlots',
 'ExportRoundsPageSlices',
 'ExportRoundsPagePartition']
SOURCE_CONTROLS = {'rstartsGo': 'def rstartsGo (ks : @& Array Keys) (i a : Nat) (acc : Array Nat) : Array Nat :=\n'
              '  if h : i < ks.size then rstartsGo ks (i + 1) (a + ks[i].cnt) (acc.push (a + ks[i].cnt))\n'
              '  else acc\n'
              'termination_by ks.size - i',
 'rstarts': 'def rstarts (ks : @& Array Keys) (r0 : Nat) : Array Nat := rstartsGo ks 0 r0 #[r0]',
 'Seg.byRank': 'def Seg.byRank (s : Seg α) (r0 : Nat) : Seg α :=\n'
               '  let st := rstarts s.keys r0\n'
               '  ⟨s.tabs, s.keys.mapIdx fun c K => ⟨st.getD c 0, K.cnt, #[]⟩, st⟩',
 'Seg.rEnd': 'def Seg.rEnd (s : @& Seg α) (r0 : Nat) : Nat := (rstarts s.keys r0).getD s.keys.size 0',
 'Seg.adv': 'def Seg.adv (st : @& Array Nat) (n j c : Nat) : Nat :=\n'
            '  if c + 1 < n ∧ st.getD (c + 1) 0 ≤ j then Seg.adv st n j (c + 1) else c\n'
            'termination_by n - c',
 'pageGo': 'def pageGo [Inhabited α] (P : @& Pages α) (s : @& Seg α) (lo hi p : Nat) (i c : Nat)\n'
           '    (v : Array α) : Array α :=\n'
           '  if i < 4096 then\n'
           '    let j := p * 4096 + i\n'
           '    if j < lo then\n'
           '      pageGo P s lo hi p (i + 1) c (v.push ((P.atRank j).getD default))\n'
           '    else if j < hi then\n'
           '      let c := Seg.adv s.starts s.tabs.size j c\n'
           '      let x := if c < s.tabs.size ∧ s.starts.getD c 0 ≤ j ∧ j < s.starts.getD (c + 1) 0 then\n'
           '          s.atC c j\n'
           '        else s.get j\n'
           '      pageGo P s lo hi p (i + 1) c (v.push (x.getD default))\n'
           '    else v\n'
           '  else v\n'
           'termination_by 4096 - i',
 'pageOf': 'def pageOf [Inhabited α] (P : @& Pages α) (s : @& Seg α) (lo hi p : Nat) : Array α :=\n'
           '  let j0 := max lo (p * 4096)\n'
           '  pageGo P s lo hi p 0 (Seg.findGo s.starts j0 0 s.tabs.size) (Array.mkEmpty 4096)',
 'pagesFrom': 'def pagesFrom (lo : Nat) : Nat := lo / 4096\n'
              '@[inline] def pagesCount (lo hi : Nat) : Nat := (hi + 4095) / 4096 - lo / 4096',
 'pagesCount': 'def pagesCount (lo hi : Nat) : Nat := (hi + 4095) / 4096 - lo / 4096',
 'slice': 'def slice (p0 cnt m j : Nat) : Nat × Nat :=\n  (p0 + j * cnt / m, p0 + (j + 1) * cnt / m)',
 'pagesSlice': 'def pagesSlice [Inhabited α] (P : @& Pages α) (s : @& Seg α) (lo hi a b : Nat) :\n'
               '    Array (Array α) :=\n'
               '  go a (Array.mkEmpty (b - a))\n'
               'where\n'
               '  go (p : Nat) (acc : Array (Array α)) : Array (Array α) :=\n'
               '    if p < b then go (p + 1) (acc.push (pageOf P s lo hi p)) else acc\n'
               '  termination_by b - p',
 'finSlice': 'def finSlice [Inhabited α] (P : @& Pages α) (s : @& Seg α) (m c : Nat) : Array (Array α) :=\n'
             '  let hi := s.rEnd P.n\n'
             '  let ab := slice (pagesFrom P.n) (pagesCount P.n hi) m c\n'
             '  pagesSlice P (s.byRank P.n) P.n hi ab.1 ab.2'}
ROCQ_CONTROLS = {'ExportRoundsRankStarts': ['Fixpoint fuel steps(ks:list Keys)i a acc:=match steps with\n'
                            ' |0=>acc|S steps=>if i<?length ks then let next:=a+count(nth i ks default)in\n'
                            '   fuel steps ks(S i)next(acc++[next])else acc end.',
                            'Definition go ks i a acc:=fuel(length ks-i)ks i a acc.',
                            'Definition starts ks base:=go ks 0 base[base].',
                            'Fixpoint spec ks base i:=match i with 0=>base|S i=>spec ks base i+count(nth i '
                            'ks default)end.'],
 'ExportRoundsByRank': ['Fixpoint indexed A B(f:nat->A->B)i xs:=match xs with\n'
                        ' |[]=>[]|x::xs=>f i x::indexed A B f(S i)xs end.',
                        'Definition byRank A(s:ExportRoundsSegment.Seg A)base:=\n'
                        ' let st:=ExportRoundsRankStarts.starts(ExportRoundsSegment.keys s)base in\n'
                        ' ExportRoundsSegment.mkSeg A(ExportRoundsSegment.tabs s)\n'
                        ' (indexed _ _ (fun c key=>ExportRoundsKeys.mkKeys(nth c st '
                        '0)(ExportRoundsKeys.count key)[])0(ExportRoundsSegment.keys s))st.',
                        'Definition rEnd A(s:ExportRoundsSegment.Seg A)base:=\n'
                        ' nth(length(ExportRoundsSegment.keys '
                        's))(ExportRoundsRankStarts.starts(ExportRoundsSegment.keys s)base)0.'],
 'ExportRoundsAdvance': ['Fixpoint fuel steps starts n j c:=match steps with\n'
                         ' |0=>c|S steps=>if(S c<?n)&&(nth(S c)starts 0<=?j)then fuel steps starts n j(S '
                         'c)else c end.',
                         'Definition adv starts n j c:=fuel(n-c)starts n j c.'],
 'ExportRoundsPageBuild': ['Definition value A(default:A)found:=match found with Some x=>x|None=>default '
                           'end.',
                           'Definition select A(s:ExportRoundsSegment.Seg A)c j:=\n'
                           ' if(c<?length(ExportRoundsSegment.tabs s))&&ExportRoundsSegment.holds A s c j\n'
                           ' then ExportRoundsSegment.atC A s c j else ExportRoundsSegment.get A s j.',
                           'Fixpoint fuel A(default:A)steps(prior:ExportRoundsPages.Pages '
                           'A)(s:ExportRoundsSegment.Seg A)lo hi p i c acc:=\n'
                           ' match steps with\n'
                           ' |0=>acc|S steps=>if i<?4096 then let j:=p*4096+i in\n'
                           '   if j<?lo then fuel A default steps prior s lo hi p(S i)c(acc++[value A '
                           'default(ExportRoundsPages.atRank A prior j)])\n'
                           '   else if j<?hi then\n'
                           '     let next:=ExportRoundsAdvance.adv(ExportRoundsSegment.starts '
                           's)(length(ExportRoundsSegment.tabs s))j c in\n'
                           '     fuel A default steps prior s lo hi p(S i)next(acc++[value A default(select '
                           'A s next j)])\n'
                           '   else acc else acc end.',
                           'Definition pageGo A default prior s lo hi p i c acc:=fuel A default(4096-i)prior '
                           's lo hi p i c acc.',
                           'Definition pageOf A default prior s lo hi p:=pageGo A default prior s lo hi p 0\n'
                           ' (ExportRoundsSegment.findGo(ExportRoundsSegment.starts s)(Nat.max '
                           'lo(p*4096))0(length(ExportRoundsSegment.tabs s)))[].'],
 'ExportRoundsPageMeaning': ['Definition entry A(default:A)prior s lo j:=value A default\n'
                             ' (if j<?lo then ExportRoundsPages.atRank A prior j else '
                             'ExportRoundsSegment.get A s j).',
                             'Fixpoint prefix A(f:nat->A)steps hi p i:=match steps with\n'
                             ' |0=>[]|S steps=>if i<?4096 then let j:=p*4096+i in\n'
                             '   if j<?hi then f j::prefix A f steps hi p(S i)else[]else[]end.'],
 'ExportRoundsPageSlices': ['Definition pagesFrom lo:=lo/4096.',
                            'Definition pagesCount lo hi:=(hi+4095)/4096-lo/4096.',
                            'Definition slice p0 count owners owner:=(p0+owner*count/owners,p0+S '
                            'owner*count/owners).',
                            'Fixpoint rangeFuel A(f:nat->A)steps p bound acc:=match steps with\n'
                            ' |0=>acc|S steps=>if p<?bound then rangeFuel A f steps(S p)bound(acc++[f '
                            'p])else acc end.',
                            'Definition rangeGo A f p bound acc:=rangeFuel A f(bound-p)p bound acc.',
                            'Definition pagesSlice A default prior s lo hi a b:=rangeGo _ '
                            '(ExportRoundsPageBuild.pageOf A default prior s lo hi)a b[].',
                            'Definition finSlice A default(prior:ExportRoundsPages.Pages '
                            'A)(s:ExportRoundsSegment.Seg A)owners owner:=\n'
                            ' let hi:=ExportRoundsByRank.rEnd A s(ExportRoundsPages.count prior)in\n'
                            ' let ab:=slice(pagesFrom(ExportRoundsPages.count '
                            'prior))(pagesCount(ExportRoundsPages.count prior)hi)owners owner in\n'
                            ' pagesSlice A default prior(ExportRoundsByRank.byRank A '
                            's(ExportRoundsPages.count prior))(ExportRoundsPages.count prior)hi(fst ab)(snd '
                            'ab).'],
 'ExportRoundsPagePartition': ['Definition cut p0 count owners j:=p0+j*count/owners.',
                               'Fixpoint join A(f:nat->list A)n:=match n with 0=>[]|S n=>join A f n++f n '
                               'end.']}
def main():
    for p, h in PINS.items():
        assert sha(ROOT.parent / p) == h, p
    source = (ROOT.parent / next(iter(PINS))).read_text()
    for body in SOURCE_CONTROLS.values():
        contains(source, body)
    for module, bodies in ROCQ_CONTROLS.items():
        text = (ROOT / "rocq" / (module + ".v")).read_text()
        for body in bodies:
            contains(text, body)
    print(json.dumps({"status": "passed", "source_files": PINS,
        "complete_source_controls": SOURCE_CONTROLS,
        "rocq_sources": {f"rocq/{m}.v": sha(ROOT / "rocq" / f"{m}.v") for m in MODULES},
        "endpoints": ["ExportRoundsRankStarts.source", "ExportRoundsRankStarts.correct", "ExportRoundsByRank.get_slot",
            "ExportRoundsAdvance.source", "ExportRoundsPageBuild.source", "ExportRoundsPageMeaning.page_values",
            "ExportRoundsPageSlots.length", "ExportRoundsPageSlots.slot", "ExportRoundsPageSlices.source",
            "ExportRoundsPageSlices.slot", "ExportRoundsPagePartition.partition", "ExportRoundsPagePartition.pages_join"],
        "scope": "Exact rank-start accumulation and byRank key mapping preserve original chunk-slot lookup. Actual measured cursor advancement and pageGo/pageOf publish precisely the prior/window rank value with source default fillers; page length and every slot, including partial final pages, are checked under monotone segment starts and ordered rank limits. Actual per-owner integer-division slices join to exactly the whole page interval for positive owner counts. These are reviewed pure-array source transcriptions with kernel-checked Rocq equations and refinement. Finished-page splicing and full table invariants, complete round execution, owner protocol, scheduler and native execution remain separate."}, indent=2))

if __name__ == "__main__":
    main()
