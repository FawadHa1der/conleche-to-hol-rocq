#!/usr/bin/env python3
"""Identity gate for reviewed actual base building and executable worker values."""
import hashlib,json
from pathlib import Path
def contains(source,fragment):
    assert fragment in source,fragment
ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS = {'upstream-con-leche/ConLeche/Verify/Cached/ParInstall.lean': '51356b447c3264f9d5976bc67b194dde698078e4040c971b05281a2db7e32131',
 'upstream-con-leche/ConLeche/Verify/Cached/ViewCongr.lean': '479dbf03a98c636fcb995c9ea39fad81323ba459a1aff7d00d740923c820df06',
 'upstream-con-leche/ConLeche/Cached/Installed.lean': '865db57afba8bc168d14b1653c5e1edfc0404f97ee5d21595f8216b3a3cf64f6'}
MODULES = ['SourceBaseInsert',
 'SourceBaseBuilder',
 'SourceViewMap',
 'SourceDeferredSupport',
 'SourceWorkerView',
 'SourceIndexTwin',
 'CachedViewGuards',
 'SourceValueInstall',
 'SourceBuiltCommit']
SOURCE_CONTROLS = {'upstream-con-leche/ConLeche/Verify/Cached/ParInstall.lean': {'SlotsOf': 'def SlotsOf (slots : Array (Name '
                                                                          '× Nat × Nat)) (m : Std.HashMap '
                                                                          'Name (Nat × Nat × Nat)) :\n'
                                                                          '    Prop :=\n'
                                                                          '  ∀ (n : Name) (c : Nat) (x : Nat '
                                                                          '× Nat),\n'
                                                                          '    m[n]? = some (c, x) → ∃ h : c '
                                                                          '< slots.size, slots[c].1 = n',
                                                               'shardInsert': 'def shardInsert (slots : '
                                                                              'Array (Name × Nat × Nat)) '
                                                                              '(off : Nat) (cs : Array Nat)\n'
                                                                              '    (m : Std.HashMap Name '
                                                                              '(Nat × Nat × Nat)) : '
                                                                              'Std.HashMap Name (Nat × Nat × '
                                                                              'Nat) :=\n'
                                                                              '  cs.foldl (fun m i =>\n'
                                                                              '    match slots[off + i]? '
                                                                              'with\n'
                                                                              '    | some s => m.insertIfNew '
                                                                              's.1 (off + i, s.2)\n'
                                                                              '    | none => m) m',
                                                               'buildShard': 'def buildShard (slots : Array '
                                                                             '(Name × Nat × Nat)) (offs : '
                                                                             'Array Nat)\n'
                                                                             '    (buckets : Array (Array '
                                                                             '(Array Nat))) (s : Nat) : '
                                                                             'Std.HashMap Name (Nat × Nat × '
                                                                             'Nat) :=\n'
                                                                             '  (Array.range '
                                                                             'buckets.size).foldl (fun m t '
                                                                             '=>\n'
                                                                             '    shardInsert slots '
                                                                             '(offs[t]?.getD 0) '
                                                                             '((buckets[t]?.bind '
                                                                             '(·[s]?)).getD #[]) m) {}',
                                                               'BuiltShard': 'abbrev BuiltShard (slots : '
                                                                             'Array (Name × Nat × Nat)) '
                                                                             '(offs : Array Nat)\n'
                                                                             '    (buckets : Array (Array '
                                                                             '(Array Nat))) : Type :=\n'
                                                                             '  { m : Std.HashMap Name (Nat '
                                                                             '× Nat × Nat) // ∃ s, m = '
                                                                             'buildShard slots offs buckets '
                                                                             's }',
                                                               'workerView': 'def workerView (B : BaseIdx) '
                                                                             '(S : Slots) (v : Nat) : FEnv '
                                                                             ':=\n'
                                                                             '  ⟨⟨[], []⟩, {}, v, ⟨B, S, v⟩, '
                                                                             '[], {}⟩',
                                                               'valueStep': 'def valueStep (W : FEnv) : '
                                                                            'Declaration →\n'
                                                                            '    Option (Except CheckError '
                                                                            '(ConstantInfo × ValueGroup))\n'
                                                                            '  | .defnDecl cv value hint =>\n'
                                                                            '    if natOpNames.contains '
                                                                            'cv.name || '
                                                                            'natDivModNames.contains cv.name '
                                                                            'then none\n'
                                                                            '    else some (match '
                                                                            'installGuardsC W cv value {} '
                                                                            'with\n'
                                                                            '      | .ok (_, _) => .ok '
                                                                            '(.defnInfo cv value hint, '
                                                                            '⟨.defn, cv, value⟩)\n'
                                                                            '      | .error e => .error e)\n'
                                                                            '  | .thmDecl cv value =>\n'
                                                                            '    some (match installHeaderC '
                                                                            'W cv ({} : CState).flushed '
                                                                            'with\n'
                                                                            '      | .ok (_, _) => .ok '
                                                                            '(.thmInfo cv, ⟨.thm, cv, '
                                                                            'value⟩)\n'
                                                                            '      | .error e => .error e)\n'
                                                                            '  | .opaqueDecl cv value =>\n'
                                                                            '    if reduceOpNames.contains '
                                                                            'cv.name then none\n'
                                                                            '    else some (match '
                                                                            'installGuardsC W cv value {} '
                                                                            'with\n'
                                                                            '      | .ok (_, _) => .ok '
                                                                            '(.axiomInfo cv, ⟨.opaque, cv, '
                                                                            'value⟩)\n'
                                                                            '      | .error e => .error e)\n'
                                                                            '  | _ => none'},
 'upstream-con-leche/ConLeche/Verify/Cached/ViewCongr.lean': {'Twin': 'structure Twin (fe₁ fe₂ : FEnv) : '
                                                                      'Prop where\n'
                                                                      '  find : fe₁.find? = fe₂.find?\n'
                                                                      '  raw : fe₁.rawTable? = '
                                                                      'fe₂.rawTable?\n'
                                                                      '  vis : fe₁.visibleBelow = '
                                                                      'fe₂.visibleBelow\n'
                                                                      '  idx₁ : IdxBelow fe₁\n'
                                                                      '  idx₂ : IdxBelow fe₂'},
 'upstream-con-leche/ConLeche/Cached/Installed.lean': {'installHeaderC': 'def installHeaderC (fe : FEnv) (cv '
                                                                         ': ConstantVal) :\n'
                                                                         '    CheckCM Unit := do\n'
                                                                         '  if (fe.find? cv.name).isSome '
                                                                         'then\n'
                                                                         '    throw (.invalid s!"duplicate '
                                                                         'declaration {cv.name}")\n'
                                                                         '  if reservedBasisNames.contains '
                                                                         'cv.name then\n'
                                                                         '    throw (.invalid s!"reserved '
                                                                         'basis name {cv.name}")\n'
                                                                         '  unless Name.nodup cv.levelParams '
                                                                         'do\n'
                                                                         '    throw (.invalid s!"duplicate '
                                                                         'universe parameters in '
                                                                         '{cv.name}")\n'
                                                                         '  unless Expr.looseBVarsBounded 0 '
                                                                         'cv.type do\n'
                                                                         '    throw (.invalid s!"loose bound '
                                                                         'variable in type of {cv.name}")\n'
                                                                         '  if Expr.hasFvar cv.type then\n'
                                                                         '    throw (.invalid s!"unexpected '
                                                                         'free variable in type of '
                                                                         '{cv.name}")\n'
                                                                         '  unless '
                                                                         'Expr.allLevelParamsDefinedC '
                                                                         'cv.levelParams cv.type do\n'
                                                                         '    throw (.invalid s!"undeclared '
                                                                         'universe parameter in type of '
                                                                         '{cv.name}")\n'
                                                                         '  unless constsResolveFC fe '
                                                                         'cv.type do\n'
                                                                         '    throw (unresolvedConstsErrorL '
                                                                         '(strLitSupportedF fe) s!"type of '
                                                                         '{cv.name}" cv.type)',
                                                       'installValueGuardsC': 'def installValueGuardsC (fe : '
                                                                              'FEnv) (cv : ConstantVal) '
                                                                              '(value : Expr) : CheckCM Unit '
                                                                              ':= do\n'
                                                                              '  unless '
                                                                              'Expr.looseBVarsBounded 0 '
                                                                              'value do\n'
                                                                              '    throw (.invalid s!"loose '
                                                                              'bound variable in value of '
                                                                              '{cv.name}")\n'
                                                                              '  if value.hasFvar then\n'
                                                                              '    throw (.invalid '
                                                                              's!"unexpected free variable '
                                                                              'in value of {cv.name}")\n'
                                                                              '  unless '
                                                                              'Expr.allLevelParamsDefinedC '
                                                                              'cv.levelParams value do\n'
                                                                              '    throw (.invalid '
                                                                              's!"undeclared universe '
                                                                              'parameter in value of '
                                                                              '{cv.name}")\n'
                                                                              '  unless constsResolveFC fe '
                                                                              'value do\n'
                                                                              '    throw '
                                                                              '(unresolvedConstsErrorL '
                                                                              '(strLitSupportedF fe) '
                                                                              's!"value of {cv.name}" value)',
                                                       'installGuardsC': 'def installGuardsC (fe : FEnv) (cv '
                                                                         ': ConstantVal) (value : Expr) :\n'
                                                                         '    CheckCM Unit := do\n'
                                                                         '  flushC\n'
                                                                         '  installHeaderC fe cv\n'
                                                                         '  installValueGuardsC fe cv value',
                                                       'installStepC': 'def installStepC (pins : List '
                                                                       'NatOpPinSet) (i : Nat) (fe : FEnv)\n'
                                                                       '    (pend : Array PendingCheck) :\n'
                                                                       '    Declaration → CheckCM (FEnv × '
                                                                       'Array PendingCheck)\n'
                                                                       '  | .defnDecl cv value hint =>\n'
                                                                       '    if natOpNames.contains cv.name '
                                                                       '|| natDivModNames.contains cv.name '
                                                                       'then do\n'
                                                                       '      pure (← checkDeclStepC mode '
                                                                       'pins fe (.defnDecl cv value hint), '
                                                                       'pend)\n'
                                                                       '    else do\n'
                                                                       '      installGuardsC fe cv value\n'
                                                                       '      -- RC linearity: the counter '
                                                                       'is read BEFORE the push, so that\n'
                                                                       '      -- `fe` reaches `push` '
                                                                       'unshared (read after it, the push '
                                                                       'copies\n'
                                                                       '      -- the whole index at every '
                                                                       'install)\n'
                                                                       '      let vis := fe.visibleBelow\n'
                                                                       '      pure (fe.push (.defnInfo cv '
                                                                       'value hint),\n'
                                                                       '        pend.push ⟨⟨.defn, cv, '
                                                                       'value⟩, i, vis⟩)\n'
                                                                       '  | .thmDecl cv value => do\n'
                                                                       '    -- a theorem installs BY '
                                                                       "STATEMENT: the header's install "
                                                                       'half\n'
                                                                       '    -- only; the value is recorded '
                                                                       'raw and never touched here (phase B\n'
                                                                       '    -- guards it, `checkPending`), '
                                                                       'so phase A never enters a\n'
                                                                       "    -- theorem's body\n"
                                                                       '    flushC\n'
                                                                       '    installHeaderC fe cv\n'
                                                                       '    let vis := fe.visibleBelow\n'
                                                                       '    pure (fe.push (.thmInfo cv),\n'
                                                                       '      pend.push ⟨⟨.thm, cv, value⟩, '
                                                                       'i, vis⟩)\n'
                                                                       '  | .opaqueDecl cv value =>\n'
                                                                       '    if reduceOpNames.contains '
                                                                       'cv.name then do\n'
                                                                       '      pure (← checkDeclStepC mode '
                                                                       'pins fe (.opaqueDecl cv value), '
                                                                       'pend)\n'
                                                                       '    else do\n'
                                                                       '      installGuardsC fe cv value\n'
                                                                       '      let vis := fe.visibleBelow\n'
                                                                       '      pure (fe.push (.axiomInfo '
                                                                       'cv),\n'
                                                                       '        pend.push ⟨⟨.opaque, cv, '
                                                                       'value⟩, i, vis⟩)\n'
                                                                       '  | pd => do\n'
                                                                       '    pure (← checkDeclStepC mode pins '
                                                                       'fe pd, pend)'}}
ROCQ_CONTROLS = {'SourceBaseInsert': ['Definition PredictedSlots:=list(Name*(nat*nat)).\n',
                      'Definition SlotsOf(slots:PredictedSlots)(m:list(Name*Entry)):=\n'
                      ' forall n c x,get m n=Some(c,x)->exists s,nth_error slots c=Some s /\\ fst s=n.\n',
                      'Definition insertIfNew n v m:=match get m n with\n |None=>(n,v)::m|Some _=>m end.\n',
                      'Definition step(slots:PredictedSlots)off m i:=match nth_error slots(off+i)with\n'
                      ' |None=>m|Some(n,x)=>insertIfNew n(off+i,x)m end.\n',
                      'Definition shardInsert slots off cs m:=fold_left(step slots off)cs m.\n'],
 'SourceBaseBuilder': ['Definition bucket(buckets:list(list(list nat)))t s:=\n'
                       ' match nth_error buckets t with None=>[]|Some chunk=>nth s chunk [] end.\n',
                       'Definition buildShard slots(offs:list nat)buckets s:=\n'
                       ' fold_left(fun m t=>shardInsert slots(nth t offs 0)(bucket buckets t s)m)\n'
                       ' (seq 0(length buckets))[].\n',
                       'Definition BuiltShard slots offs buckets:={m:list(Name*Entry)|exists s,m=buildShard '
                       'slots offs buckets s}.\n',
                       'Definition buildBase slots offs buckets(shards:list(BuiltShard slots offs '
                       'buckets)):=map (@proj1_sig _ _)shards.\n'],
 'SourceViewMap': ['Fixpoint gather{A}(f:Name->option A)(ns:list Name):list(Name*A):=match ns with\n'
                   ' |[]=>[]|n::rest=>match f n with None=>gather f rest|Some x=>(n,x)::gather f rest end '
                   'end.\n',
                   'Fixpoint lookup{A}(m:list(Name*A))n:option A:=match m with\n'
                   ' |[]=>None|(k,x)::rest=>if Name_eqb k n then Some x else lookup rest n end.\n'],
 'SourceDeferredSupport': ['Definition keys(B:BaseIdx):=concat(map(fun m=>map fst m)B).\n',
                           'Definition indexed hash B slots v n:option(nat*ConstantInfo):=\n'
                           ' match baseGet hash B n with None=>None|Some(c,(k,j))=>\n'
                           ' if c<?v then option_map(fun ci=>(c,ci))(slotGet slots k j)else None end.\n'],
 'SourceWorkerView': ['Definition make hash B slots v:=SourceIndex.mkIndexed Env_empty\n'
                      ' (SourceViewMap.gather(indexed hash B slots v)(keys B))v[]\n'
                      ' (map snd(SourceViewMap.gather(findTable hash B slots v)(keys B))).\n'],
 'SourceIndexTwin': ['Record Twin(a b:SourceIndex.Indexed):Prop:=mkTwin{\n'
                     ' find:forall n,SourceIndex.find a n=SourceIndex.find b n;\n'
                     ' raw:forall n,SourceIndex.rawTable a n=SourceIndex.rawTable b n;\n'
                     ' visible:SourceIndex.visibleBelow a=SourceIndex.visibleBelow b;\n'
                     ' below_left:SourceIndexBelow.Below a;below_right:SourceIndexBelow.Below b}.\n'],
 'SourceValueInstall': ['Definition guards fe cv val:Result unit:=\n'
                        ' bind(CachedIndexedValues.header fe cv)(fun _=>CachedIndexedValues.valueGuards fe '
                        'cv val).\n',
                        'Definition group kind cv val:=SourceCheckerSplit.mkValueGroup kind cv val.\n',
                        'Definition valueStep fe '
                        'd:option(Result(ConstantInfo*SourceCheckerSplit.ValueGroup)):=match d with\n'
                        ' |DeclDefn cv val hint=>if Name_mem(cv_name '
                        'cv)CoreNative.CoreNative.natOpNames||Name_mem(cv_name '
                        'cv)CoreNative.CoreNative.natDivModNames\n'
                        '   then None else Some(bind(guards fe cv val)(fun _=>ret(CIDefn cv val hint,group '
                        'SourceCheckerSplit.DefinitionValue cv val)))\n'
                        ' |DeclThm cv val=>Some(bind(CachedIndexedValues.header fe cv)(fun _=>ret(CIThm '
                        'cv,group SourceCheckerSplit.TheoremValue cv val)))\n'
                        ' |DeclOpaque cv val=>if Name_mem(cv_name cv)SourceTrustStage.reduceOpNames then '
                        'None\n'
                        '   else Some(bind(guards fe cv val)(fun _=>ret(CIAxiom cv,group '
                        'SourceCheckerSplit.OpaqueValue cv val)))\n'
                        ' |_=>None end.\n',
                        'Definition drop immediate i fe pend d:=match CachedInstallDriver.step immediate i '
                        'fe pend d empty with\n'
                        ' |inl e=>inl e|inr((next,ps),_)=>inr(next,ps)end.\n',
                        'Definition attach i fe '
                        'pend(r:Result(ConstantInfo*SourceCheckerSplit.ValueGroup)):=\n'
                        ' bind r(fun pair=>ret(SourceIndex.push fe(fst '
                        'pair),pend++[CachedPending.mkPending(snd pair)i(SourceIndex.visibleBelow fe)])).\n'],
 'SourceBuiltCommit': ['Fixpoint commits(deltas:list(list ConstantInfo*list ProjTable))fe:option '
                       'SourceIndex.Indexed:=match deltas with\n'
                       ' |[]=>Some fe|(L,Q)::rest=>if SourceDeferredSlots.commitOk hash B '
                       'slots(SourceIndex.visibleBelow fe)L Q\n'
                       '   then commits rest(SourceIndexDelta.pushDelta L Q fe)else None end.\n']}
ENDPOINTS = ['SourceBaseInsert.shard_slots',
 'SourceBaseBuilder.built_base_injective',
 'SourceWorkerView.find',
 'SourceWorkerView.raw',
 'SourceWorkerView.table',
 'SourceWorkerView.below',
 'SourceIndexTwin.delta',
 'CachedViewGuards.header',
 'SourceValueInstall.commit',
 'SourceValueInstall.commit_error',
 'SourceBuiltCommit.executable_view']
SCOPE = ('Actual insertIfNew, shardInsert and buildShard folds construct BaseInj for any returned BuiltShard list; '
 'duplicate or inaccurate predictions require no separate injection premise. A finite executable worker '
 'representation is constructed only from base keys, the visibility counter and logical slot contents; its '
 'constant, raw-table and gated-table reads equal the source deferred view, and all materialized entries are '
 'below the fixed counter. Pointwise Twin is preserved by actual constant/table pushes. Exact cached '
 'declaration guards, including literal support and error categories, are congruent in reads. Successful and '
 'failing valueStep results at that worker view equal the actual serial cached install step for separable '
 'definition, theorem and opaque records. Starting from empty, actual successful commitOk guards over built '
 'shards construct successive executable Twin views without a BaseInj oracle. This is value-level refinement '
 'with an explicit hash observation and logical thunk contents, not native HashMap layout or eager thunk '
 'execution. Full cached-core and all-record install congruence, the parallel commit/worker loops, '
 'prediction/runtime task provenance and native scheduler/compiler linkage remain open.')
def main():
    for p,h in PINS.items():
        assert sha(ROOT.parent/p)==h,p
        for body in SOURCE_CONTROLS[p].values():contains((ROOT.parent/p).read_text(),body)
    for m,bodies in ROCQ_CONTROLS.items():
        for body in bodies:contains((ROOT/'rocq'/f'{m}.v').read_text(),body)
    print(json.dumps({'status':'passed','source_files':PINS,'complete_source_controls':SOURCE_CONTROLS,
      'rocq_sources':{f'rocq/{m}.v':sha(ROOT/'rocq'/f'{m}.v')for m in MODULES},
      'endpoints':ENDPOINTS,'scope':SCOPE},indent=2))
if __name__=='__main__':main()
