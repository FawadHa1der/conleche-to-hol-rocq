#!/usr/bin/env python3
"""Identity gate for reviewed cached core view-congruence contracts."""
import hashlib,json
from pathlib import Path
def contains(source,fragment):
    assert fragment in source,fragment
ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS = {'upstream-con-leche/ConLeche/Cached/CheckerC.lean': '25e68e1193c43412b549721bd8a510e295e0e31cd3db7f80e19bcac1a2a32e13',
 'upstream-con-leche/ConLeche/Verify/Cached/ViewCongr.lean': '479dbf03a98c636fcb995c9ea39fad81323ba459a1aff7d00d740923c820df06',
 'upstream-con-leche/ConLeche/Cached/ParsedC.lean': 'd0cf86da2630b3843e422c71cb4426d24bec06532f309971576d94e656335d9f'}
MODULES = ['CachedViewConstructorChecks',
 'SourceNestContextTwin',
 'SourceNestContextReads',
 'CachedViewNestContext',
 'CachedViewNestFields',
 'CachedViewNestContainer',
 'CachedViewNestPos',
 'CachedViewAbsSorts',
 'CachedRelEquality',
 'CachedViewNestRoot',
 'CachedViewBlockPositivity',
 'CachedViewClassComparison',
 'CachedViewClassFields',
 'CachedViewClassReads',
 'CachedViewRecursorTypes',
 'CachedViewGeneratedRules',
 'CachedViewGeneratedRecursors',
 'SourceStoredRulesTwin',
 'CachedTwinBlockInds',
 'CachedTwinBlockTables',
 'CachedTwinBlockPass',
 'CachedTwinBlockTail',
 'CachedTwinBlock',
 'CachedTwinImmediate']
SOURCE_CONTROLS = {'upstream-con-leche/ConLeche/Cached/CheckerC.lean': {'sharedOpsC': 'def sharedOpsC (fe : FEnv) : CheckerOps '
                                                                    'CheckCM where\n'
                                                                    '  inferType _ d e := opE mode fe '
                                                                    '(·.infer) d e\n'
                                                                    '  isDefEq _ d a b := opB mode fe d a b\n'
                                                                    '  ensureSort _ d e := opS mode fe d e\n'
                                                                    '  whnf _ d e := opE mode fe (·.whnf) d '
                                                                    'e',
                                                      'sharedOpsRuleR': 'def sharedOpsRuleR (fe : FEnv) : '
                                                                        'CheckerOps CheckCM :=\n'
                                                                        '  { sharedOpsC mode fe with\n'
                                                                        '    inferType := fun _ d e => do\n'
                                                                        '      -- the flush entering the '
                                                                        '`feR` half\n'
                                                                        '      flushC\n'
                                                                        '      let t ← opE mode fe (·.infer) '
                                                                        'd e\n'
                                                                        '      flushC\n'
                                                                        '      pure t }',
                                                      'shadowOpsC': 'def shadowOpsC : ShadowOps CheckCM :=\n'
                                                                    '  ⟨sharedOpsC mode, sharedOpsRuleR '
                                                                    'mode, flushC, structWalkersC, '
                                                                    'classFeROvl⟩',
                                                      'checkBlockPassS': 'def checkBlockPassS (fe : FEnv) '
                                                                         '(p₀ : BlockParts) (isRec : Bool) '
                                                                         ':\n'
                                                                         '    CheckCM (BlockPass FEnv) := '
                                                                         'do\n'
                                                                         '  let (fe₁, cvTas, p₁) ← '
                                                                         'checkBlockIndsF (sharedOpsC mode '
                                                                         'fe) fe p₀ isRec\n'
                                                                         '  let pC := p₀.complete p₁\n'
                                                                         '  flushC\n'
                                                                         '  let (ctorsAs, sortsss) ← '
                                                                         'checkBlockCtorsF (sharedOpsC mode '
                                                                         'fe₁) fe₁ fe₁ pC.toBlockShape\n'
                                                                         '    (pC.members.zip cvTas)\n'
                                                                         '  let (ctx, holes) ← blockNestCtx '
                                                                         'pC.toBlockShape cvTas fe₁.find?\n'
                                                                         '  let (rd, Ms) ← checkBlockClasses '
                                                                         '(sharedOpsC mode fe₁) fe₁ '
                                                                         'pC.toBlockShape\n'
                                                                         '    ctx.params ctorsAs\n'
                                                                         '  let (kinds, nfs, pos) ← '
                                                                         'checkBlockPositivity (sharedOpsC '
                                                                         'mode fe₁) fe₁.env fe₁.find?\n'
                                                                         '    pC cvTas ctorsAs\n'
                                                                         '  let st ← nestSeeds (sharedOpsC '
                                                                         'mode fe₁) fe₁.env ctx (classSeeds '
                                                                         'ctx holes Ms) pos\n'
                                                                         '  pure ⟨fe₁, cvTas, pC, ctorsAs, '
                                                                         'sortsss, kinds, nfs, ctx.params, '
                                                                         'rd, Ms, st.ctorNfs⟩',
                                                      'checkBlockTailS': 'def checkBlockTailS (block : List '
                                                                         'ConstantInfo) (q : BlockPass FEnv) '
                                                                         ':\n'
                                                                         '    CheckCM FEnv :=\n'
                                                                         '  match q with\n'
                                                                         '  | ⟨env₁, cvTas, p, ctorsAs, '
                                                                         'sortsss, kinds, _nfs, params, rd, '
                                                                         'cls, tbl⟩ => do\n'
                                                                         '  let _isorts ← '
                                                                         'checkBlockIdxSortsF (sharedOpsC '
                                                                         'mode env₁) env₁ p.toBlockShape\n'
                                                                         '    (p.members.zip cvTas)\n'
                                                                         '  let fe₂ := consBlockCtorsF p.nP '
                                                                         'ctorsAs env₁\n'
                                                                         '  flushC\n'
                                                                         '  let out ← genRecCheck '
                                                                         '(shadowOpsC mode) fe₂ '
                                                                         'p.toBlockShape\n'
                                                                         '    (blockNestedBit p.toBlockShape '
                                                                         'kinds) params tbl.toList rd cls '
                                                                         'cvTas block\n'
                                                                         '  let recs := blockRecInfosTF '
                                                                         'fe₂.find? p.toBlockShape 0 out\n'
                                                                         '  checkBlockTablesF (m := CheckCM) '
                                                                         'structWalkersC p.toBlockShape\n'
                                                                         '    (p.members.zip (ctorsAs.zip '
                                                                         'sortsss)) (FEnv.pushAll recs fe₂)',
                                                      'checkBlockKS': 'def checkBlockKS (fe : FEnv) (block : '
                                                                      'List ConstantInfo) (p₀ : BlockParts) '
                                                                      ':\n'
                                                                      '    CheckCM FEnv := do\n'
                                                                      '  unless (p₀.allCtors.map '
                                                                      '(·.1.name)).Nodup ∧ '
                                                                      'p₀.memberNames.Nodup do\n'
                                                                      '    throw (.invalid "direct rec: '
                                                                      'duplicate constructor")\n'
                                                                      '  flushC\n'
                                                                      '  let q ← checkBlockPassS mode fe p₀ '
                                                                      '(blockRawRec p₀)\n'
                                                                      '  checkBlockTailS mode block q\n'
                                                                      '\n'
                                                                      'end ConLeche.Cached'},
 'upstream-con-leche/ConLeche/Verify/Cached/ViewCongr.lean': {'Twin': 'structure Twin (fe₁ fe₂ : FEnv) : '
                                                                      'Prop where\n'
                                                                      '  find : fe₁.find? = fe₂.find?\n'
                                                                      '  raw : fe₁.rawTable? = '
                                                                      'fe₂.rawTable?\n'
                                                                      '  vis : fe₁.visibleBelow = '
                                                                      'fe₂.visibleBelow\n'
                                                                      '  idx₁ : IdxBelow fe₁\n'
                                                                      '  idx₂ : IdxBelow fe₂',
                                                              'PushedFrom': 'def PushedFrom (fe₁ fe₂ : FEnv) '
                                                                            '(a₁ a₂ : FEnv) : Prop :=\n'
                                                                            '  ∃ L Q, a₁ = FEnv.pushDelta L '
                                                                            'Q fe₁ ∧ a₂ = FEnv.pushDelta L Q '
                                                                            'fe₂',
                                                              'PassRel': 'def PassRel (fe₁ fe₂ : FEnv) (q₁ '
                                                                         'q₂ : BlockPass FEnv) : Prop :=\n'
                                                                         '  ∃ (L : List ConstantInfo) (Q : '
                                                                         'List ProjTable),\n'
                                                                         '    q₁ = { q₂ with env₁ := '
                                                                         'FEnv.pushDelta L Q fe₁ } ∧ q₂.env₁ '
                                                                         '= FEnv.pushDelta L Q fe₂'},
 'upstream-con-leche/ConLeche/Cached/ParsedC.lean': {'checkDeclC': 'def checkDeclC (pins : List NatOpPinSet) '
                                                                   '(fe : FEnv) (pd : Declaration) :\n'
                                                                   '    CheckCM FEnv :=\n'
                                                                   '  match pd with\n'
                                                                   '  | .defnDecl cv value hint => do\n'
                                                                   '    checkConstantValC mode fe cv\n'
                                                                   '    if natOpNames.contains cv.name || '
                                                                   'natDivModNames.contains cv.name then\n'
                                                                   '      let ci ← checkDefnValCI mode fe cv '
                                                                   'value hint\n'
                                                                   '      let fe2 := fe.overlay [ci]\n'
                                                                   '      if natOpNames.contains cv.name '
                                                                   'then\n'
                                                                   '        unless natOpGuardF fe2 cv.name '
                                                                   '&&\n'
                                                                   '            (natOpDeps cv.name).all '
                                                                   '(natOpStoredOkF fe2) do\n'
                                                                   '          throw (.notImplemented\n'
                                                                   '            s!"nonstandard structural '
                                                                   'Nat operation environment ({cv.name})")\n'
                                                                   '        match fe2.find? cv.name with\n'
                                                                   "        | some (.defnInfo _ value' _) "
                                                                   '=>\n'
                                                                   '          let ok ← certifyNatEqs '
                                                                   '(sharedOpsC mode fe) fe.env\n'
                                                                   '            ((natOpEquations 0 '
                                                                   'cv.name).map fun eq =>\n'
                                                                   '              (Expr.substConst0 cv.name '
                                                                   "value' eq.1,\n"
                                                                   '               Expr.substConst0 cv.name '
                                                                   "value' eq.2))\n"
                                                                   '          unless ok do\n'
                                                                   '            throw (.notImplemented\n'
                                                                   '              s!"nonstandard structural '
                                                                   'Nat operation ({cv.name})")\n'
                                                                   '        | _ => throw (.internal\n'
                                                                   '            s!"structural Nat operation '
                                                                   'not stored ({cv.name})")\n'
                                                                   '      if natDivModNames.contains cv.name '
                                                                   'then\n'
                                                                   '        checkDivModPinF (sharedOpsC mode '
                                                                   'fe) pins fe fe2 cv.name\n'
                                                                   '      pure (fe.push ci)\n'
                                                                   '    else\n'
                                                                   '      throw (.internal s!"definition '
                                                                   '{cv.name} reached the ordinary step")\n'
                                                                   '  | .thmDecl cv _ =>\n'
                                                                   '    throw (.internal s!"theorem '
                                                                   '{cv.name} reached the ordinary step")\n'
                                                                   '  | .opaqueDecl cv value => do\n'
                                                                   '    checkConstantValC mode fe cv\n'
                                                                   '    -- only a `reduce*` opaque reaches '
                                                                   'this step: phase A installs the\n'
                                                                   '    -- others (`installStepC`)\n'
                                                                   '    if reduceOpNames.contains cv.name '
                                                                   'then do\n'
                                                                   '      let ci ← checkOpaqueValCI mode fe '
                                                                   'cv value\n'
                                                                   '      checkReducePinF (sharedOpsC mode '
                                                                   'fe) fe (fe.overlay [ci]) cv.name value\n'
                                                                   '      pure (fe.push ci)\n'
                                                                   '    else\n'
                                                                   '      throw (.internal s!"opaque '
                                                                   '{cv.name} reached the ordinary step")\n'
                                                                   '  | .axiomDecl cv =>\n'
                                                                   "    -- `checkDecl`'s twin (task #293): "
                                                                   '`Quot.sound` is the pinned\n'
                                                                   "    -- quotient block's own record — "
                                                                   'compared with the pin, installing\n'
                                                                   '    -- nothing, declining on a '
                                                                   'mismatch.\n'
                                                                   '    if cv.name = quotSoundName then\n'
                                                                   '      (if ConstantInfo.canonEq '
                                                                   '(.axiomInfo cv) (quotBasis.getD 4 '
                                                                   '(.axiomInfo default)) then\n'
                                                                   '        pure fe\n'
                                                                   '      else\n'
                                                                   '        throw (.notImplemented "quotient '
                                                                   'soundness axiom mismatch"))\n'
                                                                   '    else do\n'
                                                                   '      checkConstantValC mode fe cv\n'
                                                                   '      if stdAxiomOkF fe cv then\n'
                                                                   '        pure (fe.push (.axiomInfo cv))\n'
                                                                   '      else if cv.name = '
                                                                   'trustCompilerName then\n'
                                                                   '        if trustCompilerOkF fe cv then\n'
                                                                   '          pure (fe.push (.axiomInfo '
                                                                   'cv))\n'
                                                                   '        else throw (.notImplemented\n'
                                                                   '          s!"unsupported '
                                                                   'Lean.trustCompiler shape ({cv.name})")\n'
                                                                   '      else if cv.name = ofReduceNatName '
                                                                   '∨ cv.name = ofReduceBoolName then\n'
                                                                   '        if ofReduceAxOkF fe cv then\n'
                                                                   '          pure (fe.push (.axiomInfo '
                                                                   'cv))\n'
                                                                   '        else throw (.notImplemented\n'
                                                                   '          s!"unsupported compiler-trust '
                                                                   'axiom environment ({cv.name})")\n'
                                                                   '      else if cv.name = propextName ∨ '
                                                                   'cv.name = choiceName then\n'
                                                                   '        throw (.notImplemented '
                                                                   's!"standard axiom shape mismatch '
                                                                   '({cv.name})")\n'
                                                                   '      else if cv.name = sorryAxName '
                                                                   'then\n'
                                                                   '        pure fe\n'
                                                                   '      else\n'
                                                                   '        throw (.notImplemented '
                                                                   '(nonStdAxiomMsg cv.name))\n'
                                                                   '  | .basisDecl kind => checkBasisDeclC '
                                                                   'fe kind\n'
                                                                   '  | .indDecl block nP =>\n'
                                                                   '    -- **THE PINNED BASIS BLOCKS** '
                                                                   "(`checkDecl`'s twin, task #293): the\n"
                                                                   "    -- stream's own `Nat` block, "
                                                                   'recognised here and installed as the\n'
                                                                   '    -- pin; a block under a pinned name '
                                                                   'that does not match falls\n'
                                                                   '    -- through and the reserved-name '
                                                                   'check rejects it.\n'
                                                                   '    match basisPinHit block with\n'
                                                                   '    | some kind => checkBasisDeclC fe '
                                                                   'kind\n'
                                                                   '    | none =>\n'
                                                                   "    -- TASK #228: the stream's DECLARED "
                                                                   'parameter count, checked before\n'
                                                                   "    -- the dispatch (`checkDecl`'s "
                                                                   'twin).\n'
                                                                   '    if indParamsOk nP block then\n'
                                                                   '      -- ONE ROUTE (task #210), '
                                                                   'dispatched by the RECOGNISER alone '
                                                                   '(task\n'
                                                                   '      -- #219): a recognised block is '
                                                                   "the installer's, nested ones\n"
                                                                   '      -- included; any other declines '
                                                                   '(`checkShapelessS`).\n'
                                                                   '      match blockParts? nP block with\n'
                                                                   '      | some p => checkBlockKS mode fe '
                                                                   'block p\n'
                                                                   '      | none => checkShapelessS mode fe '
                                                                   'block\n'
                                                                   '    else throw (.invalid "number of '
                                                                   'parameters mismatch")\n'
                                                                   '  | .quotDecl k cv =>\n'
                                                                   "    -- `checkDecl`'s twin (task #293): "
                                                                   'the `type` record installs the\n'
                                                                   '    -- pinned block whole, the other '
                                                                   'members install nothing, and a\n'
                                                                   '    -- record that does not match its '
                                                                   'pin is a positive decline.\n'
                                                                   '    if quotPinHit k cv then\n'
                                                                   '      (match k with\n'
                                                                   '       | .type => checkBasisDeclC fe '
                                                                   '.quotK\n'
                                                                   '       | _ => pure fe)\n'
                                                                   '    else throw (.notImplemented (match k '
                                                                   'with\n'
                                                                   '      | .sound => "quotient soundness '
                                                                   'axiom mismatch"\n'
                                                                   '      | _ => "quotient declaration '
                                                                   'mismatch"))',
                                                     'checkDeclStepC': 'def checkDeclStepC (pins : List '
                                                                       'NatOpPinSet) (fe : FEnv) (pd : '
                                                                       'Declaration) :\n'
                                                                       '    CheckCM FEnv := do\n'
                                                                       '  flushC\n'
                                                                       '  checkDeclC mode pins fe pd\n'
                                                                       '\n'
                                                                       'end ConLeche.Cached'}}
ROCQ_CONTROLS = {'SourceNestContextTwin': ['Record Equal(a b:NestCtx):Prop:=mkEqual{\n'
                           ' names:ctxNames a=ctxNames b;lps:ctxLps a=ctxLps b;\n'
                           ' num_params:ctxNumParams a=ctxNumParams b;num_indices:ctxNumIndices '
                           'a=ctxNumIndices b;\n'
                           ' params:ctxParams a=ctxParams b;sort:ctxSort a=ctxSort b;\n'
                           ' read:forall n,ctxFind a n=ctxFind b n}.\n'],
 'CachedViewNestContext': ['Definition Related(x y:NestCtx*list Expr):=SourceNestContextTwin.Equal(fst '
                           'x)(fst y)/\\snd x=snd y.\n'],
 'CachedViewNestFields': ['Definition Walks(x y:CachedBlockPositivity.Walk):=forall prog d k e st,Same(x '
                          'prog d k e st)(y prog d k e st).\n'],
 'CachedTwinBlockInds': ['Definition Related a b(x y:SourceIndex.Indexed*(list '
                         'ConstantVal*InductiveBlocks.BlockShape)):=\n'
                         ' SourcePushedFrom.Pushed a b(fst x)(fst y)/\\snd x=snd y.\n'],
 'CachedTwinBlockPass': ['Definition payload q:=(passFormers q,passShape q,passCtors q,passSorts q,passKinds '
                         'q,passNormals q,\n'
                         ' passParams q,passReading q,passClasses q,passTable q).\n',
                         'Definition Related a b(x y:Pass):=SourcePushedFrom.Pushed a b(passEnv x)(passEnv '
                         'y)/\\payload x=payload y.\n']}
ENDPOINTS = ['CachedViewConstructorChecks.block',
 'SourceNestContextTwin.ctor',
 'CachedViewNestContext.block',
 'CachedViewNestPos.walk',
 'CachedViewBlockPositivity.check',
 'CachedViewGeneratedRecursors.check',
 'SourceStoredRulesTwin.records',
 'CachedTwinBlockPass.check',
 'CachedTwinBlockTail.check',
 'CachedTwinBlock.check',
 'CachedTwinImmediate.check',
 'CachedTwinImmediate.step']
SCOPE = ('Complete actual general inductive installation congruence now includes former and constructor checks, '
 'pointwise-equal constructed nested contexts, every finite positivity walk and group/seed loop, '
 'recursor-class reading and classification, generated recursor types/rules at the actual read-only overlay, '
 'stored rule K/eta metadata, and projection tables. Actual checkBlock and every immediate declaration arm '
 'return the same exact error or an identical concrete ordered constant/table push delta with exactly the '
 'same successor cache, for arbitrary caches and every finite fuel. Actual cached-knot equality supplies all '
 'core and shadow-overlay operations; no block-installer, callback, positivity or generated-rule oracle '
 'remains in this view-congruence theorem. The full all-record parallel install-result/commit and worker '
 'loops, prediction/runtime task provenance, and native hash/thunk/scheduler/compiler linkage remain open.')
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
