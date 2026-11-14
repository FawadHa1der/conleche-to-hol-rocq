#!/usr/bin/env python3
"""Identity gate for reviewed cached core view-congruence contracts."""
import hashlib,json
from pathlib import Path
def contains(source,fragment):
    assert fragment in source,fragment
ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS = {'upstream-con-leche/ConLeche/Verify/Cached/ViewCongr.lean': '479dbf03a98c636fcb995c9ea39fad81323ba459a1aff7d00d740923c820df06',
 'upstream-con-leche/ConLeche/Cached/ParsedC.lean': 'd0cf86da2630b3843e422c71cb4426d24bec06532f309971576d94e656335d9f'}
MODULES = ['CachedRelRun',
 'SourceDeltaAlgebra',
 'SourcePushedFrom',
 'SourceDeltaEffects',
 'CachedTwinBasis',
 'CachedTwinQuotient',
 'CachedViewDeclarations',
 'SourceTwinOverlay',
 'CachedViewAxiomPins',
 'CachedTwinAxiom',
 'CachedViewNatPins',
 'CachedViewWfPins',
 'CachedViewNatEquations',
 'CachedViewReduceCertificate',
 'CachedTwinReduce',
 'CachedViewWfChecks',
 'CachedTwinNatDefinition',
 'CachedViewBlockOps',
 'CachedViewFormerChecks',
 'SourceBlockDeltas']
SOURCE_CONTROLS = {'upstream-con-leche/ConLeche/Verify/Cached/ViewCongr.lean': {'RelRun': 'def RelRun {α : Type} (R : α → α → '
                                                                        'Prop) (x₁ x₂ : CheckCM α) : Prop '
                                                                        ':=\n'
                                                                        '  ∀ s, (∃ e, x₁ s = .error e ∧ x₂ s '
                                                                        '= .error e) ∨\n'
                                                                        "    (∃ a₁ a₂ s', x₁ s = .ok (a₁, "
                                                                        "s') ∧ x₂ s = .ok (a₂, s') ∧ R a₁ "
                                                                        'a₂)',
                                                              'PushedFrom': 'def PushedFrom (fe₁ fe₂ : FEnv) '
                                                                            '(a₁ a₂ : FEnv) : Prop :=\n'
                                                                            '  ∃ L Q, a₁ = FEnv.pushDelta L '
                                                                            'Q fe₁ ∧ a₂ = FEnv.pushDelta L Q '
                                                                            'fe₂',
                                                              'EnvFree': 'structure EnvFree (ops : '
                                                                         'CheckerOps m) : Prop where\n'
                                                                         '  inferType : ∀ e, ops.inferType e '
                                                                         '= ops.inferType Env.empty\n'
                                                                         '  isDefEq : ∀ e, ops.isDefEq e = '
                                                                         'ops.isDefEq Env.empty\n'
                                                                         '  ensureSort : ∀ e, ops.ensureSort '
                                                                         'e = ops.ensureSort Env.empty\n'
                                                                         '  whnf : ∀ e, ops.whnf e = '
                                                                         'ops.whnf Env.empty',
                                                              'installStep': 'def installStep (mode : '
                                                                             'CheckMode) (pins : List '
                                                                             'NatOpPinSet) (W : FEnv) (pd : '
                                                                             'Declaration) :\n'
                                                                             '    Except CheckError (List '
                                                                             'ConstantInfo × List ProjTable '
                                                                             '× Option ValueGroup) :=\n'
                                                                             '  match valueStep W pd with\n'
                                                                             '  | some (.ok (ci, vg)) => .ok '
                                                                             '([ci], [], some vg)\n'
                                                                             '  | some (.error e) => .error '
                                                                             'e\n'
                                                                             '  | none =>\n'
                                                                             '    match checkDeclStepC mode '
                                                                             'pins W pd {} with\n'
                                                                             "    | .ok (W', _) => .ok "
                                                                             "(W'.env.consts.reverse, "
                                                                             "W'.env.tables.reverse, none)\n"
                                                                             '    | .error e => .error e'},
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
ROCQ_CONTROLS = {'CachedRelRun': ['Definition Rel{A}(R:A->A->Prop)(x y:CheckCM A):=forall s,\n'
                  ' (exists e,x s=inl e/\\y s=inl e)\\/\n'
                  ' (exists u v out,x s=ret(u,out)/\\y s=ret(v,out)/\\R u v).\n'],
 'SourcePushedFrom': ['Definition Pushed(a b x y:SourceIndex.Indexed):=exists L Q,x=pushDelta L Q '
                      'a/\\y=pushDelta L Q b.\n'],
 'CachedViewBlockOps': ['Record Equal(p q:Ops):Prop:=mkEqual{\n'
                        ' infer:forall a b d e,Same(opInfer p a d e)(opInfer q b d e);\n'
                        ' equal:forall a b d x y,Same(opDefEq p a d x y)(opDefEq q b d x y);\n'
                        ' sort:forall a b d e,Same(opEnsureSort p a d e)(opEnsureSort q b d e);\n'
                        ' normal:forall a b d e,Same(opWhnf p a d e)(opWhnf q b d e)}.\n'],
 'SourceBlockDeltas': ['Fixpoint formers p isRec cvs i:=match cvs with[]=>[]|cv::rest=>\n'
                       ' CIInd cv(B.blockCapsAt p i isRec)::formers p isRec rest(S i)end.\n',
                       'Definition constructors np ctors:=map(fun pair=>CICtor(fst pair)np(snd '
                       'pair))ctors.\n',
                       'Definition groups np ctors:=concat(map(constructors np)ctors).\n']}
ENDPOINTS = ['CachedRelRun.success',
 'SourcePushedFrom.transitive',
 'SourceDeltaEffects.worker',
 'CachedTwinBasis.check',
 'CachedTwinQuotient.check',
 'CachedTwinAxiom.check',
 'CachedTwinReduce.check',
 'CachedTwinNatDefinition.check',
 'CachedViewDeclarations.run',
 'SourceTwinOverlay.read',
 'CachedViewBlockOps.shared',
 'CachedViewFormerChecks.agree',
 'SourceBlockDeltas.constructor_pushed']
SCOPE = ('Exact worker/serial installation congruence now covers basis and quotient records, axiom pins including '
 'compiler-trust and Quot.sound, reduce-operation opaques, and native definitions including ordered '
 'structural and WF-certificate searches. Runs have identical errors or the same concrete ordered push delta '
 'and exact successor cache. The actual cached core supplies callback equality; bounded views have equal '
 'read-only overlays. Ordinary declaration checks, shared block-operation instances, former telescope '
 'normalization/agreement and exact former/constructor push deltas are also proved. General inductive '
 'installation congruence, the actual all-record parallel commit/worker loops, prediction/runtime task '
 'provenance and native hash/thunk/scheduler/compiler linkage remain open.')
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
