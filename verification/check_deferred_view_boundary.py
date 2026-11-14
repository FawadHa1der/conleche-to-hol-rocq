#!/usr/bin/env python3
"""Identity gate for reviewed deferred base and view commit contracts."""
import hashlib,json
from pathlib import Path
def contains(source,fragment):
    assert fragment in source,fragment
ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS = {'upstream-con-leche/ConLeche/Kernel/FEnv.lean': 'dc6d9caa0d5931ff0f66c773ce29d2e9a8955aa34e60bdc6b99852701c4e6294',
 'upstream-con-leche/ConLeche/Verify/Cached/ParInstall.lean': '51356b447c3264f9d5976bc67b194dde698078e4040c971b05281a2db7e32131',
 'upstream-con-leche/ConLeche/Kernel/Inductives/BlockInstallF.lean': '0de6cd54af8e1faecaf143d5674ae9e72f87197c05729cde7515af625d5de736'}
MODULES = ['SourceDeferredBase',
 'SourceDeferredSlots',
 'SourceDeferredCounter',
 'SourceIndexBelow',
 'SourceDeferredAgreement',
 'SourceIndexDelta',
 'SourceDeferredBatch',
 'SourceDeferredView']
SOURCE_CONTROLS = {'upstream-con-leche/ConLeche/Kernel/FEnv.lean': {'baseShard': '@[inline] def baseShard (n : Name) (m : Nat) '
                                                               ': Nat := (n.hashData >>> 32).toNat % m',
                                                  'baseGet?': 'def baseGet? (idx : Array (Std.HashMap Name '
                                                              '(Nat × Nat × Nat))) (n : Name) :\n'
                                                              '    Option (Nat × Nat × Nat) :=\n'
                                                              '  match idx[baseShard n idx.size]? with\n'
                                                              '  | some m => m[n]?\n'
                                                              '  | none => none',
                                                  'FBase.find?': 'def FBase.find? (b : FBase) (n : Name) : '
                                                                 'Option ConstantInfo :=\n'
                                                                 '  match baseGet? b.idx n with\n'
                                                                 '  | some (c, k, j) =>\n'
                                                                 '    if c < b.below then\n'
                                                                 '      if h : k < b.slots.size then '
                                                                 '(b.slots[k]).get.1[j]? else none\n'
                                                                 '    else none\n'
                                                                 '  | none => none',
                                                  'ProjTable.lastOf?': 'def ProjTable.lastOf? (T : Name) : '
                                                                       'List ProjTable → Option ProjTable\n'
                                                                       '  | [] => none\n'
                                                                       '  | t :: ts =>\n'
                                                                       '    match ProjTable.lastOf? T ts '
                                                                       'with\n'
                                                                       '    | some r => some r\n'
                                                                       '    | none => if t.structName == T '
                                                                       'then some t else none',
                                                  'FBase.findTable?': 'def FBase.findTable? (b : FBase) (T : '
                                                                      'Name) : Option ProjTable :=\n'
                                                                      '  match baseGet? b.idx T with\n'
                                                                      '  | some (c, k, _) =>\n'
                                                                      '    if c < b.below then\n'
                                                                      '      if h : k < b.slots.size then '
                                                                      'ProjTable.lastOf? T '
                                                                      '(b.slots[k]).get.2 else none\n'
                                                                      '    else none\n'
                                                                      '  | none => none',
                                                  'push': 'def push (fe : FEnv) (ci : ConstantInfo) : FEnv '
                                                          ':=\n'
                                                          '  ⟨⟨ci :: fe.env.consts, fe.env.tables⟩, '
                                                          'fe.idx.insert ci.name (fe.visibleBelow, ci),\n'
                                                          '   fe.visibleBelow + 1, fe.base, fe.ovl, fe.tbls⟩',
                                                  'pushTable': 'def pushTable (fe : FEnv) (t : ProjTable) : '
                                                               'FEnv :=\n'
                                                               '  ⟨⟨fe.env.consts, t :: fe.env.tables⟩, '
                                                               'fe.idx, fe.visibleBelow, fe.base, fe.ovl,\n'
                                                               '   fe.tbls.insert t.structName t⟩',
                                                  'pushTables': 'def pushTables : List ProjTable → FEnv → '
                                                                'FEnv\n'
                                                                '  | [], fe => fe\n'
                                                                '  | t :: Q, fe => pushTables Q '
                                                                '(fe.pushTable t)'},
 'upstream-con-leche/ConLeche/Verify/Cached/ParInstall.lean': {'IdxBelow': 'def IdxBelow (fe : FEnv) : Prop '
                                                                           ':=\n'
                                                                           '  fe.ovl = [] ∧\n'
                                                                           '    ∀ (n : Name) (c : Nat) (ci : '
                                                                           'ConstantInfo), fe.idx[n]? = some '
                                                                           '(c, ci) → c < fe.visibleBelow',
                                                               'BaseInj': 'def BaseInj (B : BaseIdx) : Prop '
                                                                          ':=\n'
                                                                          '  ∀ (n₁ n₂ : Name) (c : Nat) (x₁ '
                                                                          'x₂ : Nat × Nat),\n'
                                                                          '    baseGet? B n₁ = some (c, x₁) '
                                                                          '→ baseGet? B n₂ = some (c, x₂) → '
                                                                          'n₁ = n₂',
                                                               'workerView': 'def workerView (B : BaseIdx) '
                                                                             '(S : Slots) (v : Nat) : FEnv '
                                                                             ':=\n'
                                                                             '  ⟨⟨[], []⟩, {}, v, ⟨B, S, v⟩, '
                                                                             '[], {}⟩',
                                                               'ViewAgrees': 'structure ViewAgrees (B : '
                                                                             'BaseIdx) (S : Slots) (fe : '
                                                                             'FEnv) : Prop where\n'
                                                                             '  find : ∀ n, (workerView B S '
                                                                             'fe.visibleBelow).find? n = '
                                                                             'fe.find? n\n'
                                                                             '  raw : ∀ T, (workerView B S '
                                                                             'fe.visibleBelow).rawTable? T = '
                                                                             'fe.rawTable? T',
                                                               'slotGet': 'def slotGet (S : Slots) (k j : '
                                                                          'Nat) : Option ConstantInfo :=\n'
                                                                          '  if h : k < S.size then '
                                                                          '(S[k]).get.1[j]? else none',
                                                               'slotTables': 'def slotTables (S : Slots) (k '
                                                                             ': Nat) : Option (List '
                                                                             'ProjTable) :=\n'
                                                                             '  if h : k < S.size then some '
                                                                             '(S[k]).get.2 else none',
                                                               'slotIs': 'def slotIs (S : Slots) (k j : Nat) '
                                                                         '(ci : ConstantInfo) : Bool :=\n'
                                                                         '  match slotGet S k j with\n'
                                                                         "  | some ci' => withPtrEq ci' ci "
                                                                         "(fun _ => decide (ci' = ci)) (fun "
                                                                         'h => by simp [h])\n'
                                                                         '  | none => false',
                                                               'slotTablesIs': 'def slotTablesIs (S : Slots) '
                                                                               '(k : Nat) (Q : List '
                                                                               'ProjTable) : Bool :=\n'
                                                                               '  match slotTables S k with\n'
                                                                               "  | some Q' => withPtrEq Q' "
                                                                               "Q (fun _ => decide (Q' = Q)) "
                                                                               '(fun h => by simp [h])\n'
                                                                               '  | none => false',
                                                               'slotOk': 'def slotOk (B : BaseIdx) (S : '
                                                                         'Slots) (Q : List ProjTable) (v : '
                                                                         'Nat) (ci : ConstantInfo) :\n'
                                                                         '    Bool :=\n'
                                                                         '  match baseGet? B ci.name with\n'
                                                                         '  | some (c, k, j) => c == v && '
                                                                         'slotIs S k j ci && slotTablesIs S '
                                                                         'k Q\n'
                                                                         '  | none => false',
                                                               'slotsOk': 'def slotsOk (B : BaseIdx) (S : '
                                                                          'Slots) (Q : List ProjTable) : Nat '
                                                                          '→ List ConstantInfo → Bool\n'
                                                                          '  | _, [] => true\n'
                                                                          '  | v, ci :: L => slotOk B S Q v '
                                                                          'ci && slotsOk B S Q (v + 1) L',
                                                               'commitOk': 'def commitOk (B : BaseIdx) (S : '
                                                                           'Slots) (v : Nat) (L : List '
                                                                           'ConstantInfo)\n'
                                                                           '    (Q : List ProjTable) : Bool '
                                                                           ':=\n'
                                                                           '  slotsOk B S Q v L && Q.all '
                                                                           '(fun t => L.any (·.name == '
                                                                           't.structName))'},
 'upstream-con-leche/ConLeche/Kernel/Inductives/BlockInstallF.lean': {'FEnv.pushAll': 'def FEnv.pushAll : '
                                                                                      'List ConstantInfo → '
                                                                                      'FEnv → FEnv\n'
                                                                                      '  | [], fe => fe\n'
                                                                                      '  | ci :: rest, fe => '
                                                                                      'FEnv.pushAll rest '
                                                                                      '(fe.push ci)',
                                                                      'FEnv.pushDelta': 'def FEnv.pushDelta '
                                                                                        '(L : List '
                                                                                        'ConstantInfo) (Q : '
                                                                                        'List ProjTable) (fe '
                                                                                        ': FEnv) : FEnv :=\n'
                                                                                        '  FEnv.pushTables Q '
                                                                                        '(FEnv.pushAll L '
                                                                                        'fe)'}}
ROCQ_CONTROLS = {'SourceDeferredBase': ['Definition Entry:=(nat*(nat*nat))%type.\n',
                        'Definition BaseIdx:=list(list(Name*Entry)).\n',
                        'Definition Slots:=list(list ConstantInfo*list ProjTable).\n',
                        'Definition shard(hash:Name->nat)n m:=Nat.modulo(Nat.shiftr(hash n)32)m.\n',
                        'Fixpoint get(entries:list(Name*Entry))n:=match entries with\n'
                        ' |[]=>None|(key,v)::rest=>if Name_eqb key n then Some v else get rest n end.\n',
                        'Definition baseGet hash(B:BaseIdx)n:=match nth_error B(shard hash n(length B))with\n'
                        ' |None=>None|Some entries=>get entries n end.\n',
                        'Definition slotGet(S:Slots)k j:=match nth_error S k with '
                        'None=>None|Some(cs,_)=>nth_error cs j end.\n',
                        'Definition slotTables(S:Slots)k:=option_map snd(nth_error S k).\n',
                        'Fixpoint lastTable n(ts:list ProjTable):=match ts with\n'
                        ' |[]=>None|t::rest=>match lastTable n rest with\n'
                        '   |Some out=>Some out|None=>if Name_eqb(pt_structName t)n then Some t else None '
                        'end end.\n',
                        'Definition find hash B S below n:=match baseGet hash B n with\n'
                        ' |None=>None|Some(c,(k,j))=>if c<?below then slotGet S k j else None end.\n',
                        'Definition findTable hash B S below n:=match baseGet hash B n with\n'
                        ' |None=>None|Some(c,(k,_))=>if c<?below then\n'
                        '   match slotTables S k with None=>None|Some ts=>lastTable n ts end else None '
                        'end.\n',
                        'Definition BaseInj hash B:=forall n m c x y,baseGet hash B n=Some(c,x)->baseGet '
                        'hash B m=Some(c,y)->n=m.\n'],
 'SourceDeferredSlots': ['Definition table_eq_dec:forall a b:ProjTable,{a=b}+{a<>b}.\n',
                         'Definition tablesEq(a b:list ProjTable):=if list_eq_dec table_eq_dec a b then true '
                         'else false.\n',
                         'Definition slotIs slots k j ci:=match slotGet slots k j with None=>false|Some '
                         "ci'=>ci_eqb ci' ci end.\n",
                         'Definition slotTablesIs slots k Q:=match slotTables slots k with None=>false|Some '
                         "Q'=>tablesEq Q' Q end.\n",
                         'Definition slotOk hash B slots Q v ci:=match baseGet hash B(ci_name ci)with\n'
                         ' |None=>false|Some(c,(k,j))=>(c=?v)&&slotIs slots k j ci&&slotTablesIs slots k Q '
                         'end.\n',
                         'Fixpoint slotsOk hash B slots Q v L:=match L with\n'
                         ' |[]=>true|ci::rest=>slotOk hash B slots Q v ci&&slotsOk hash B slots '
                         'Q(Datatypes.S v)rest end.\n',
                         'Definition commitOk hash B slots v L Q:=slotsOk hash B slots Q v L&&\n'
                         ' forallb(fun t=>existsb(fun ci=>Name_eqb(ci_name ci)(pt_structName t))L)Q.\n'],
 'SourceIndexBelow': ['Definition Below fe:=SourceIndex.ovl fe=[]/\\forall n c '
                      'ci,SourceIndex.getIndex(SourceIndex.index fe)n=Some(c,ci)->c<SourceIndex.visibleBelow '
                      'fe.\n'],
 'SourceDeferredAgreement': ['Definition Constants hash B slots fe:=forall n,\n'
                             ' SourceDeferredBase.find hash B slots(SourceIndex.visibleBelow '
                             'fe)n=SourceIndex.find fe n.\n'],
 'SourceIndexDelta': ['Fixpoint pushAll L fe:=match L with[]=>fe|ci::rest=>pushAll rest(SourceIndex.push fe '
                      'ci)end.\n',
                      'Definition pushDelta L Q fe:=SourceIndex.pushTables Q(pushAll L fe).\n'],
 'SourceDeferredBatch': ['Definition names L n:=existsb(fun ci=>Name_eqb(ci_name ci)n)L.\n'],
 'SourceDeferredView': ['Record Agrees hash B slots fe:Prop:=mkAgrees{\n'
                        ' constants:SourceDeferredAgreement.Constants hash B slots fe;\n'
                        ' raw:forall n,findTable hash B slots(SourceIndex.visibleBelow '
                        'fe)n=SourceIndex.rawTable fe n}.\n',
                        'Definition workerTable hash B slots v n:=match find hash B slots v n with '
                        'None=>None|Some _=>findTable hash B slots v n end.\n']}
SCOPE = ('Exact deferred FBase value lookups use the source sharding observation, visibility counter, slot contents '
 'and last-installed projection table. Actual slotIs, slotTablesIs, slotsOk and commitOk guards derive their '
 'constant/table witnesses with lawful structural equality. Checked visibility advances expose exactly the '
 'predicted name; serial IdxBelow, pushAll and pushDelta preserve counters and lookup behavior. Starting '
 'from the empty serial index, an actual successful commitOk preserves full ViewAgrees for constants, raw '
 'tables and gated table lookup under BaseInj. Hash-data observations and logical thunk contents are '
 'explicit inputs; native hashing/blocking/pointer behavior remain separate. Construction of BaseInj by the '
 'actual prediction/shard builder, executable cached worker-view congruence, parallel commit/worker loops '
 'and native scheduler/compiler linkage remain open.')
def main():
    for p,h in PINS.items():
        assert sha(ROOT.parent/p)==h,p
        for body in SOURCE_CONTROLS[p].values():contains((ROOT.parent/p).read_text(),body)
    for m,bodies in ROCQ_CONTROLS.items():
        for body in bodies:contains((ROOT/'rocq'/f'{m}.v').read_text(),body)
    print(json.dumps({'status':'passed','source_files':PINS,'complete_source_controls':SOURCE_CONTROLS,
      'rocq_sources':{f'rocq/{m}.v':sha(ROOT/'rocq'/f'{m}.v')for m in MODULES},
      'endpoints':['SourceDeferredBase.slot_get_source', 'SourceDeferredSlots.committed', 'SourceDeferredCounter.find_step', 'SourceIndexBelow.find_push', 'SourceIndexDelta.delta_raw', 'SourceDeferredBatch.constants', 'SourceDeferredBatch.raw_tables', 'SourceDeferredView.commit', 'SourceDeferredView.gated'],'scope':SCOPE},indent=2))
if __name__=='__main__':main()
