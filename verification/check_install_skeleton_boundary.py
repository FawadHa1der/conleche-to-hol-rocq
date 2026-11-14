#!/usr/bin/env python3
"""Identity gate for reviewed declaration skeleton and slot prediction contracts."""
import hashlib,json
from pathlib import Path
def contains(source,fragment):
    assert fragment in source,fragment
ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS = {'upstream-con-leche/ConLeche/Cached/InstallSkel.lean': '5a3a98897fad1dd96b1b3055e349e162fcd1f4e7c4f53fa3f7fadac5ad3bbec0',
 'upstream-con-leche/ConLeche/Cached/Installed.lean': '865db57afba8bc168d14b1653c5e1edfc0404f97ee5d21595f8216b3a3cf64f6',
 'upstream-con-leche/ConLeche/Verify/Cached/ViewCongr.lean': '479dbf03a98c636fcb995c9ea39fad81323ba459a1aff7d00d740923c820df06',
 'upstream-con-leche/ConLeche/Driver/ParInstall.lean': '81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787'}
MODULES = ['SourceInstallSkel',
 'CachedYields',
 'SourceSkelPush',
 'CachedSkelFormers',
 'CachedSkelConstructors',
 'CachedSkelRecursors',
 'CachedSkelBlock',
 'CachedSkelImmediate',
 'SourceSkelAppend',
 'CachedSkelDriver',
 'SourceWorkerPrediction',
 'SourceSkelCounters']
SOURCE_CONTROLS = {'upstream-con-leche/ConLeche/Cached/InstallSkel.lean': {'InstallSkel': 'inductive InstallSkel where\n'
                                                                        '  | ax   (n : Name)\n'
                                                                        '  | defn (n : Name)\n'
                                                                        '  | thm  (n : Name)\n'
                                                                        '  | ind  (n : Name)\n'
                                                                        '  | ctor (n : Name) (numParams '
                                                                        'numFields : Nat)\n'
                                                                        '  | recr (n : Name) (majorIdx '
                                                                        'rulePrefix : Nat)\n'
                                                                        '  deriving DecidableEq, Repr, '
                                                                        'Inhabited',
                                                         'skelName': 'def skelName : InstallSkel → Name\n'
                                                                     '  | .ax n | .defn n | .thm n | .ind n '
                                                                     '=> n\n'
                                                                     '  | .ctor n _ _ | .recr n _ _ => n',
                                                         'ciSkel': 'def ciSkel : ConstantInfo → InstallSkel\n'
                                                                   '  | .axiomInfo cv => .ax cv.name\n'
                                                                   '  | .defnInfo cv _ _ => .defn cv.name\n'
                                                                   '  | .thmInfo cv => .thm cv.name\n'
                                                                   '  | .indInfo cv _ => .ind cv.name\n'
                                                                   '  | .ctorInfo cv nP nF => .ctor cv.name '
                                                                   'nP nF\n'
                                                                   '  | .recInfo cv mI rP _ => .recr cv.name '
                                                                   'mI rP',
                                                         'envSkels': 'def envSkels (env : Env) : List '
                                                                     'InstallSkel := env.consts.map ciSkel',
                                                         'sumCtorSkels': 'def sumCtorSkels (nP : Nat) (cs : '
                                                                         'List (Name × Nat)) (sk : List '
                                                                         'InstallSkel) :\n'
                                                                         '    List InstallSkel :=\n'
                                                                         '  cs.foldl (fun acc c => .ctor c.1 '
                                                                         'nP c.2 :: acc) sk',
                                                         'blockIndSkels': 'def blockIndSkels : List '
                                                                          'MemberShape → List InstallSkel → '
                                                                          'List InstallSkel\n'
                                                                          '  | [], sk => sk\n'
                                                                          '  | ms :: rest, sk => '
                                                                          'blockIndSkels rest (.ind '
                                                                          'ms.cvT.name :: sk)',
                                                         'blockCtorSkels': 'def blockCtorSkels (nP : Nat) : '
                                                                           'List MemberShape → List '
                                                                           'InstallSkel → List InstallSkel\n'
                                                                           '  | [], sk => sk\n'
                                                                           '  | ms :: rest, sk =>\n'
                                                                           '    blockCtorSkels nP rest '
                                                                           '(sumCtorSkels nP (ms.ctors.map '
                                                                           'fun c => (c.1.name, c.2)) sk)',
                                                         'blockRecSkels': 'def blockRecSkels (q : '
                                                                          'BlockShape) : Nat → List RecShape '
                                                                          '→ List InstallSkel →\n'
                                                                          '    List InstallSkel\n'
                                                                          '  | _, [], sk => sk\n'
                                                                          '  | r, rc :: rest, sk =>\n'
                                                                          '    blockRecSkels q (r + 1) rest\n'
                                                                          '      (.recr rc.cvR.name '
                                                                          '(q.majorIdxAt r) (q.rulePrefixAt '
                                                                          'r) :: sk)',
                                                         'blockSkels': 'def blockSkels (p : BlockParts) (sk '
                                                                       ': List InstallSkel) : List '
                                                                       'InstallSkel :=\n'
                                                                       '  blockRecSkels p.toBlockShape 0 '
                                                                       'p.recs\n'
                                                                       '    (blockCtorSkels p.nP p.members '
                                                                       '(blockIndSkels p.members sk))',
                                                         'indDeclSkels': 'def indDeclSkels (nP : Nat) (block '
                                                                         ': List ConstantInfo) (sk : List '
                                                                         'InstallSkel) :\n'
                                                                         '    List InstallSkel :=\n'
                                                                         '  match blockParts? nP block with\n'
                                                                         '  | some p => blockSkels p sk\n'
                                                                         '  | none => sk',
                                                         'declCSkels': 'def declCSkels : Declaration → List '
                                                                       'InstallSkel → List InstallSkel\n'
                                                                       '  | .defnDecl cv _ _, sk => .defn '
                                                                       'cv.name :: sk\n'
                                                                       '  | .thmDecl cv _, sk => .thm '
                                                                       'cv.name :: sk\n'
                                                                       '  | .opaqueDecl cv _, sk => .ax '
                                                                       'cv.name :: sk\n'
                                                                       '  | .axiomDecl cv, sk =>\n'
                                                                       '    -- task #293: `Quot.sound` is '
                                                                       "the pinned quotient block's own\n"
                                                                       '    -- record and installs nothing '
                                                                       'of its own, like `sorryAx`\n'
                                                                       '    if cv.name = sorryAxName ∨ '
                                                                       'cv.name = quotSoundName then sk\n'
                                                                       '    else .ax cv.name :: sk\n'
                                                                       '  | .basisDecl kind, sk =>\n'
                                                                       '    kind.declsA.foldl (fun acc ci => '
                                                                       'ciSkel ci :: acc) sk\n'
                                                                       '  -- task #293: the quotient '
                                                                       "package's `type` record installs "
                                                                       'the\n'
                                                                       '  -- pinned block; its other records '
                                                                       'are members of that block\n'
                                                                       '  | .quotDecl k _, sk =>\n'
                                                                       '    match k with\n'
                                                                       '    | .type => '
                                                                       'BasisKind.quotK.declsA.foldl (fun '
                                                                       'acc ci => ciSkel ci :: acc) sk\n'
                                                                       '    | _ => sk\n'
                                                                       '  | .indDecl block nP, sk =>\n'
                                                                       '    -- task #293: a block the fold '
                                                                       'recognises as a pinned one installs\n'
                                                                       '    -- the pin\n'
                                                                       '    match basisPinHit block with\n'
                                                                       '    | some kind => kind.declsA.foldl '
                                                                       '(fun acc ci => ciSkel ci :: acc) sk\n'
                                                                       '    | none => indDeclSkels nP block '
                                                                       'sk',
                                                         'predictSlots': 'def predictSlots (pd : '
                                                                         'Declaration) : Array Name :=\n'
                                                                         '  ((declCSkels pd []).map '
                                                                         'skelName).reverse.toArray\n'
                                                                         '\n'
                                                                         'end ConLeche.Cached'},
 'upstream-con-leche/ConLeche/Cached/Installed.lean': {'installStepC': 'def installStepC (pins : List '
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
                                                                       'fe pd, pend)',
                                                       'checkDecls': 'def checkDecls (mode : CheckMode) '
                                                                     '(pins : List NatOpPinSet)\n'
                                                                     '    (ds : Array Declaration) :\n'
                                                                     '    Except (CheckError × Nat) Env := '
                                                                     'do\n'
                                                                     '  let p ← ds.foldlM (installDeclStep '
                                                                     'mode pins) (0, mkFEnv Env.empty, #[])\n'
                                                                     '  checkPendingList mode p.2.1 '
                                                                     'p.2.2.toList\n'
                                                                     '  pure p.2.1.env'},
 'upstream-con-leche/ConLeche/Verify/Cached/ViewCongr.lean': {'installStep': 'def installStep (mode : '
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
 'upstream-con-leche/ConLeche/Driver/ParInstall.lean': {'workerRes': 'def workerRes (mode : CheckMode) (ds : '
                                                                     'Array Declaration) (B : BaseIdx) (S : '
                                                                     'Slots)\n'
                                                                     '    (vis : Array Nat) (k : Nat) : '
                                                                     'Except CheckError (List ConstantInfo × '
                                                                     'List ProjTable × Option ValueGroup) '
                                                                     ':=\n'
                                                                     '  match ds[k]?, vis[k]? with\n'
                                                                     '  | some pd, some v => installStep '
                                                                     'mode natOpPinSets (workerView B S v) '
                                                                     'pd\n'
                                                                     '  | _, _ => .error (.internal '
                                                                     '"parallel install: no such record")'}}
ROCQ_CONTROLS = {'SourceInstallSkel': ['Inductive InstallSkel:=\n'
                       '| Ax:Name->InstallSkel | Defn:Name->InstallSkel | Thm:Name->InstallSkel\n'
                       '| Ind:Name->InstallSkel | Ctor:Name->nat->nat->InstallSkel | '
                       'Recr:Name->nat->nat->InstallSkel.\n',
                       'Definition skelName s:=match s with Ax n|Defn n|Thm n|Ind n|Ctor n _ _|Recr n _ _=>n '
                       'end.\n',
                       'Definition ciSkel ci:=match ci with\n'
                       '|CIAxiom cv=>Ax(cv_name cv)|CIDefn cv _ _=>Defn(cv_name cv)|CIThm cv=>Thm(cv_name '
                       'cv)\n'
                       '|CIInd cv _=>Ind(cv_name cv)|CICtor cv np nf=>Ctor(cv_name cv)np nf\n'
                       '|CIRec cv mi rp _=>Recr(cv_name cv)mi rp end.\n',
                       'Definition envSkels env:=map ciSkel(env_consts env).\n',
                       'Definition sumCtorSkels np cs sk:=fold_left(fun acc c=>Ctor(fst c)np(snd c)::acc)cs '
                       'sk.\n',
                       'Fixpoint blockIndSkels members sk:=match members with\n'
                       '|[]=>sk|ms::rest=>blockIndSkels rest(Ind(cv_name(B.ms_cvT ms))::sk)end.\n',
                       'Fixpoint blockCtorSkels np members sk:=match members with\n'
                       '|[]=>sk|ms::rest=>blockCtorSkels np rest(sumCtorSkels np(map(fun c=>(cv_name(fst '
                       'c),snd c))(B.ms_ctors ms))sk)end.\n',
                       'Fixpoint blockRecSkels p i recs sk:=match recs with\n'
                       '|[]=>sk|rc::rest=>blockRecSkels p(S i)rest(Recr(cv_name(B.rs_cvR rc))(B.majorIdxAt p '
                       'i)(B.rulePrefixAt p i)::sk)end.\n',
                       'Definition shapeSkels p sk:=blockRecSkels p 0(B.bs_recs p)\n'
                       ' (blockCtorSkels(B.bs_nP p)(B.bs_members p)(blockIndSkels(B.bs_members p)sk)).\n',
                       'Definition blockSkels p:=shapeSkels(B.toBlockShape p).\n',
                       'Definition indDeclSkels np block sk:=match B.blockParts np block with Some '
                       'p=>blockSkels p sk|None=>sk end.\n',
                       'Definition basisSkels kind sk:=fold_left(fun acc ci=>ciSkel '
                       'ci::acc)(SourceBasisStage.declarations kind)sk.\n',
                       'Definition declCSkels d sk:=match d with\n'
                       '|DeclDefn cv _ _=>Defn(cv_name cv)::sk|DeclThm cv _=>Thm(cv_name cv)::sk\n'
                       '|DeclOpaque cv _=>Ax(cv_name cv)::sk\n'
                       '|DeclAxiom cv=>if Name_eqb(cv_name cv)sorryAxName||Name_eqb(cv_name cv)quotSoundName '
                       'then sk else Ax(cv_name cv)::sk\n'
                       '|DeclBasis kind=>basisSkels kind sk\n'
                       '|DeclQuot kind _=>match kind with QType=>basisSkels BasisQuot sk|_=>sk end\n'
                       '|DeclInd block np=>match SourcePins.basisPinHit block with Some kind=>basisSkels '
                       'kind sk|None=>indDeclSkels np block sk end end.\n',
                       'Definition predictSlots d:=rev(map skelName(declCSkels d [])).\n',
                       'Definition streamSkels ds:=fold_left(fun sk d=>declCSkels d sk)ds [].\n'],
 'CachedYields': ['Definition Yields {A}(m:CheckCM A)(P:A->Prop):=forall s a post,m s=ret(a,post)->P a.\n'],
 'SourceSkelPush': ['Definition skels fe:=envSkels(SourceIndex.environment fe).\n'],
 'CachedSkelFormers': ['Definition Shape fe p rec(q:SourceIndex.Indexed*(list ConstantVal*B.BlockShape)):=\n'
                       ' exists s,snd(snd q)=B.withSort p s /\\\n'
                       ' map cv_name(fst(snd q))=B.memberNames p /\\\n'
                       ' fst q=consBlockInds(snd(snd q))rec(fst(snd q))0 fe.\n'],
 'CachedSkelBlock': ['Definition PassSpec fe p(q:Pass):=\n'
                     ' SourceSkelPush.skels(passEnv q)=blockIndSkels(B.bs_members p)(SourceSkelPush.skels '
                     'fe) /\\\n'
                     ' exists s,passShape q=B.withSort p s /\\ passCtors q=map B.ms_ctors(B.bs_members '
                     'p).\n'],
 'SourceSkelCounters': ['Definition Delta fe next:=exists L Q,next=SourceIndexDelta.pushDelta L Q fe.\n',
                        'Definition predictedEnd ds start:=fold_left(fun c d=>c+length(predictSlots d))ds '
                        'start.\n']}
ENDPOINTS = ['CachedSkelFormers.skeleton',
 'CachedSkelConstructors.groups',
 'CachedSkelRecursors.generated',
 'CachedSkelBlock.check',
 'CachedSkelImmediate.step',
 'CachedSkelDriver.accepted',
 'CachedSkelDriver.modes',
 'SourceWorkerPrediction.worker',
 'SourceSkelCounters.declaration',
 'SourceSkelCounters.install']
SCOPE = ('The actual source InstallSkel, declCSkels and predictSlots computations are ported. Every successful '
 'actual cached installation step and serial fold installs exactly the declaration-only skeleton at every '
 'mode and finite core fuel, including all pinned bases, quotient records, normalized general formers, '
 'constructors, generated recursors and projection-table tails. No core-success, block-installer or '
 'result-shape oracle is assumed. Trusted/verified accepting outputs consequently have exactly the same '
 'skeletons. Every actual accepting worker publishes exactly the predicted names and count in push order. '
 'Successful bounded serial steps and prefixes advance by exactly the predicted slot counts. Prediction '
 'chunk/shard coverage and duplicate handling, table ownership and native publication/observation provenance '
 'must still connect these results to misprediction exclusion; runtime and compiler linkage remain open.')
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
