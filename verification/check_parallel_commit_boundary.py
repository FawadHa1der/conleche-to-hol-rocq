#!/usr/bin/env python3
"""Identity gate for reviewed cached core view-congruence contracts."""
import hashlib,json
from pathlib import Path
def contains(source,fragment):
    assert fragment in source,fragment
ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS = {'upstream-con-leche/ConLeche/Verify/Cached/ViewCongr.lean': '479dbf03a98c636fcb995c9ea39fad81323ba459a1aff7d00d740923c820df06',
 'upstream-con-leche/ConLeche/Driver/ParInstall.lean': '81cb17cb6680554b59f3b95d4ef2865814f32d7d714178612caa8d0a4d6df787'}
MODULES = ['SourceRecordInstall',
 'SourceRecordCommit',
 'SourceWorkerResult',
 'SourceWorkerCommit',
 'SourceParallelCommit',
 'SourceParallelCommitCorrect',
 'SourceBuiltParallelCommit',
 'SourceParallelPool',
 'SourceParallelFrontend',
 'SourceCompleteParallel']
SOURCE_CONTROLS = {'upstream-con-leche/ConLeche/Verify/Cached/ViewCongr.lean': {'installStep': 'def installStep (mode : '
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
                                                                             '    | .error e => .error e',
                                                              'pushPending': 'def pushPending (pend : Array '
                                                                             'PendingCheck) (i v : Nat) : '
                                                                             'Option ValueGroup → Array '
                                                                             'PendingCheck\n'
                                                                             '  | some vg => pend.push ⟨vg, '
                                                                             'i, v⟩\n'
                                                                             '  | none => pend'},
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
                                                                     '"parallel install: no such record")',
                                                        'slotOfRes': 'def slotOfRes : Except CheckError '
                                                                     '(List ConstantInfo × List ProjTable × '
                                                                     'Option ValueGroup) →\n'
                                                                     '    Array ConstantInfo × List '
                                                                     'ProjTable\n'
                                                                     '  | .ok (L, Q, _) => (L.toArray, Q)\n'
                                                                     '  | .error _ => (#[], [])',
                                                        'goodB': 'def goodB (ds : Array Declaration) (B : '
                                                                 'BaseIdx) (S : Slots) (vis : Array Nat) (k '
                                                                 ': Nat)\n'
                                                                 '    (r : Except CheckError (List '
                                                                 'ConstantInfo × List ProjTable × Option '
                                                                 'ValueGroup)) : Bool :=\n'
                                                                 '  match ds[k]?, vis[k]? with\n'
                                                                 '  | some pd, some v =>\n'
                                                                 '    andPinOk pd && (match r with\n'
                                                                 '      | .ok (L, Q, _) => commitOk B S v L '
                                                                 'Q\n'
                                                                 '      | .error _ => true)\n'
                                                                 '  | _, _ => false',
                                                        'GoodAt': 'def GoodAt (ds : Array Declaration) (B : '
                                                                  'BaseIdx) (S : Slots) (vis : Array Nat) (k '
                                                                  ': Nat)\n'
                                                                  '    (r : Except CheckError (List '
                                                                  'ConstantInfo × List ProjTable × Option '
                                                                  'ValueGroup)) : Prop :=\n'
                                                                  '  ∀ pd v, ds[k]? = some pd → vis[k]? = '
                                                                  'some v →\n'
                                                                  '    andPinOk pd = true ∧\n'
                                                                  '      ∀ L Q vg?, r = .ok (L, Q, vg?) → '
                                                                  'commitOk B S v L Q = true',
                                                        'WRes': 'def WRes (mode : CheckMode) (ds : Array '
                                                                'Declaration) (B : BaseIdx) (S : Slots)\n'
                                                                '    (vis : Array Nat) : Type :=\n'
                                                                '  { q : Nat × Except CheckError (List '
                                                                'ConstantInfo × List ProjTable × Option '
                                                                'ValueGroup) × Bool //\n'
                                                                '      q.2.1 = workerRes mode ds B S vis q.1 '
                                                                '∧\n'
                                                                '        (q.2.2 = true → GoodAt ds B S vis '
                                                                'q.1 q.2.1) }',
                                                        'commitLoop': 'def commitLoop (err : IO.FS.Stream) '
                                                                      '(stride total t0 : Nat)\n'
                                                                      '    (hB : BaseInj B) (sh : Shared '
                                                                      'mode ds B S vis) (cst : IO.Ref (Array '
                                                                      'Nat))\n'
                                                                      '    (p₀ : Nat × FEnv × Array '
                                                                      'PendingCheck) :\n'
                                                                      '    (k i c : Nat) → (fe : FEnv) → '
                                                                      '(pend : Array PendingCheck) →\n'
                                                                      '    fe.visibleBelow = c →\n'
                                                                      '    InstallRun mode natOpPinSets '
                                                                      '(ds.toList.take k) p₀ (i, fe, pend) '
                                                                      '→\n'
                                                                      '    IdxBelow fe → ViewAgrees B S fe '
                                                                      '→\n'
                                                                      '      IO (Except (CheckError × Nat)\n'
                                                                      "        (Σ' (p' : Nat × FEnv × Array "
                                                                      'PendingCheck),\n'
                                                                      '          PLift (InstallRun mode '
                                                                      "natOpPinSets ds.toList p₀ p')))\n"
                                                                      '  | k, i, c, fe, pend, hc, hrun, '
                                                                      'hidx, hag => do\n'
                                                                      '    if hk : k < ds.size then\n'
                                                                      '      let pd := ds[k]\n'
                                                                      '      have hlist : ds.toList.take (k '
                                                                      '+ 1) = ds.toList.take k ++ [pd] := '
                                                                      'by\n'
                                                                      '        rw [List.take_add_one]\n'
                                                                      '        simp [pd, '
                                                                      'Array.getElem?_eq_getElem hk]\n'
                                                                      '      if stride > 0 && i % stride == '
                                                                      '0 then\n'
                                                                      '        let now ← IO.monoMsNow\n'
                                                                      '        let extra ← sh.live.report '
                                                                      'fun j =>\n'
                                                                      '          match ds[j]? with\n'
                                                                      '          | some d => '
                                                                      's!"{ConLeche.Cached.declCLabel d} '
                                                                      '(#{j})"\n'
                                                                      '          | none => s!"record {j}"\n'
                                                                      '        err.putStr s!"con-leche: '
                                                                      'install {i}/{total} \\\n'
                                                                      '          {ConLeche.Cached.declCLabel '
                                                                      'pd} \\\n'
                                                                      '          t={ConLeche.Cached.msSecs '
                                                                      '(now - t0)}s{extra}\\n"\n'
                                                                      '        err.flush\n'
                                                                      '      if hv : vis[k]? = some c then\n'
                                                                      "        -- the record's install: the "
                                                                      "installer's if it is done (read\n"
                                                                      '        -- first: the common case, '
                                                                      'and no claim attempt then), here if\n'
                                                                      '        -- nobody took it, else the '
                                                                      "installer's, slept for (never spun)\n"
                                                                      '        let q? : Option (WRes mode ds '
                                                                      'B S vis) ← do\n'
                                                                      '          if let some q ← peekDone sh '
                                                                      'k then pure (some q)\n'
                                                                      '          else if ← tryTake sh k '
                                                                      'then\n'
                                                                      '            let tf0 ← '
                                                                      'IO.monoNanosNow\n'
                                                                      '            let (q, next, st) ← '
                                                                      'installTimed sh (sh.live.cur.size - '
                                                                      '1) k (← sh.selfStats.get)\n'
                                                                      '            sh.selfStats.set st\n'
                                                                      '            if let some d := next '
                                                                      'then deferRecord sh.sched d\n'
                                                                      '            let tf1 ← '
                                                                      'IO.monoNanosNow\n'
                                                                      '            cst.modify fun a => '
                                                                      '(a.modify 2 (· + 1)).modify 3 (· + '
                                                                      '(tf1 - tf0))\n'
                                                                      '            pure (some q)\n'
                                                                      '          else waitDone sh cst k\n'
                                                                      '        match q? with\n'
                                                                      '        | none => return mispredicted '
                                                                      'k i "no install result"\n'
                                                                      "        | some ⟨(k', r, good), hr, "
                                                                      'hg⟩ =>\n'
                                                                      "          if hk' : k' = k then\n"
                                                                      '            if hgood : good = true '
                                                                      'then\n'
                                                                      '              have hG : GoodAt ds B S '
                                                                      "vis k r := hk' ▸ hg hgood\n"
                                                                      "              have hG' := hG pd c "
                                                                      '(Array.getElem?_eq_getElem hk) hv\n'
                                                                      '              have hval : r = '
                                                                      'installStep mode natOpPinSets '
                                                                      '(workerView B S fe.visibleBelow) pd '
                                                                      ':= by\n'
                                                                      "                have hr' : r = "
                                                                      "workerRes mode ds B S vis k := hk' ▸ "
                                                                      'hr\n'
                                                                      "                rw [hr', hc]\n"
                                                                      '                simp only [workerRes, '
                                                                      'Array.getElem?_eq_getElem hk, hv, '
                                                                      'pd]\n'
                                                                      '              match hres : r with\n'
                                                                      '              | .ok (L, Q, vg?) =>\n'
                                                                      '                have hstep0 := '
                                                                      'installStep_commit (pins := '
                                                                      'natOpPinSets) (i := i) (pend := '
                                                                      'pend)\n'
                                                                      "                  hag hidx hG'.1 "
                                                                      '(hval.symm.trans hres)\n'
                                                                      '                have hstep : '
                                                                      'installDeclStep mode natOpPinSets (i, '
                                                                      'fe, pend) pd =\n'
                                                                      '                    .ok (i + 1, '
                                                                      'FEnv.pushDelta L Q fe, pushPending '
                                                                      'pend i c vg?) := by\n'
                                                                      '                  rw [← hc]; exact '
                                                                      'hstep0\n'
                                                                      '                commitLoop err stride '
                                                                      'total t0 hB sh cst p₀ (k + 1)\n'
                                                                      '                  (i + 1) (c + '
                                                                      'L.length) (FEnv.pushDelta L Q fe) '
                                                                      '(pushPending pend i c vg?)\n'
                                                                      '                  (by rw '
                                                                      '[FEnv.visibleBelow_pushDelta, hc])\n'
                                                                      '                  (by rw [hlist]; '
                                                                      'exact InstallRun.snoc mode hrun '
                                                                      'hstep)\n'
                                                                      '                  (hidx.pushDelta L '
                                                                      'Q)\n'
                                                                      '                  (ViewAgrees.commit '
                                                                      "hB hidx hag (hc ▸ hG'.2 L Q vg? "
                                                                      'hres))\n'
                                                                      '              | .error e =>\n'
                                                                      "                -- the serial step's "
                                                                      'error at this record, checked here\n'
                                                                      '                -- (the return type '
                                                                      'carries no proof for a rejection)\n'
                                                                      '                have _ : '
                                                                      'installDeclStep mode natOpPinSets (i, '
                                                                      'fe, pend) pd = .error (e, i) := by\n'
                                                                      '                  exact '
                                                                      'installStep_commit_error hag hidx '
                                                                      "hG'.1 (hval.symm.trans hres)\n"
                                                                      '                return .error (e, i)\n'
                                                                      '            else if andPinOk pd then\n'
                                                                      '              return mispredicted k i '
                                                                      '"a predicted slot did not match"\n'
                                                                      '            else\n'
                                                                      '              -- a failed `And` pin: '
                                                                      'the serial step rejects the record\n'
                                                                      '              -- before installing '
                                                                      'anything; its error is the verdict\n'
                                                                      '              match installDeclStep '
                                                                      'mode natOpPinSets (i, fe, pend) pd '
                                                                      'with\n'
                                                                      '              | .error e => return '
                                                                      '.error e\n'
                                                                      '              | .ok _ => return '
                                                                      'mispredicted k i "the `And` pin"\n'
                                                                      '          else return mispredicted k '
                                                                      'i "a mismatched install result"\n'
                                                                      '      else return mispredicted k i "a '
                                                                      'predicted counter did not match"\n'
                                                                      '    else\n'
                                                                      '      return .ok ⟨(i, fe, pend), ⟨by\n'
                                                                      '        rw [List.take_of_length_le '
                                                                      '(by simp; omega)] at hrun\n'
                                                                      '        exact hrun⟩⟩\n'
                                                                      '  termination_by k => ds.size - k\n'
                                                                      '\n'
                                                                      'end ParInstall'}}
ROCQ_CONTROLS = {'SourceRecordInstall': ['Definition immediate mode fuel pins:=CachedImmediate.step mode fuel '
                         'pins(CachedBlockTail.checkBlock mode fuel).\n',
                         'Definition Output:=(list ConstantInfo*list ProjTable*option '
                         'SourceCheckerSplit.ValueGroup)%type.\n',
                         'Definition installStep mode fuel pins W d:Result Output:=\n'
                         ' match SourceValueInstall.valueStep W d with\n'
                         ' |Some(inr(ci,vg))=>ret([ci],[],Some vg)\n'
                         ' |Some(inl e)=>inl e\n'
                         ' |None=>match immediate mode fuel pins W d empty with\n'
                         '   |inl e=>inl e\n'
                         '   |inr(next,_)=>ret(rev(env_consts(SourceIndex.environment '
                         'next)),rev(env_tables(SourceIndex.environment next)),None)\n'
                         '   end end.\n',
                         'Definition pushPending pend i v vg:=match vg with\n'
                         ' |Some group=>pend++[CachedPending.mkPending group i v]|None=>pend end.\n'],
 'SourceRecordCommit': ['Definition commit i fe pend(result:Result Output):CachedPending.Result '
                        'CachedInstallDriver.Accumulator:=\n'
                        ' match result with\n'
                        ' |inl e=>inl(CachedPending.CheckFailure e i)\n'
                        ' |inr(L,Q,vg)=>inr(CachedInstallDriver.mkAccumulator(S '
                        'i)(SourceIndexDelta.pushDelta L Q fe)\n'
                        '   (pushPending pend i(SourceIndex.visibleBelow fe)vg))end.\n'],
 'SourceWorkerResult': ['Definition workerRes mode fuel pins missing ds hash B slots vis k:Result Output:=\n'
                        ' match nth_error ds k,nth_error vis k with\n'
                        ' |Some d,Some v=>installStep mode fuel pins(SourceWorkerView.make hash B slots v)d\n'
                        ' |_,_=>inl missing end.\n',
                        'Definition slotOfRes(r:Result Output):=match r with|inl _=>([],[])|inr(L,Q,_) '
                        '=>(L,Q)end.\n',
                        'Definition goodB ds hash B slots vis k(r:Result Output):=\n'
                        ' match nth_error ds k,nth_error vis k with\n'
                        ' |Some d,Some v=>SourcePins.andPinOk d && match r with\n'
                        '   |inl _=>true|inr(L,Q,_)=>SourceDeferredSlots.commitOk hash B slots v L Q end\n'
                        ' |_,_=>false end.\n',
                        'Definition GoodAt ds hash B slots vis k(r:Result Output):=forall d v,\n'
                        ' nth_error ds k=Some d->nth_error vis k=Some v->SourcePins.andPinOk d=true /\\\n'
                        ' forall L Q vg,r=ret(L,Q,vg)->SourceDeferredSlots.commitOk hash B slots v L '
                        'Q=true.\n',
                        'Record Packet mode fuel pins missing ds hash B slots vis:=mkPacket{\n'
                        ' position:nat;result:Result Output;good:bool;\n'
                        ' computed:result=workerRes mode fuel pins missing ds hash B slots vis position;\n'
                        ' checked:good=true->GoodAt ds hash B slots vis position result}.\n',
                        'Definition execute mode fuel pins missing ds hash B slots vis k:\n'
                        ' Packet mode fuel pins missing ds hash B slots vis:=\n'
                        ' mkPacket mode fuel pins missing ds hash B slots vis k\n'
                        ' (workerRes mode fuel pins missing ds hash B slots vis k)\n'
                        ' (goodB ds hash B slots vis k(workerRes mode fuel pins missing ds hash B slots vis '
                        'k))\n'
                        ' eq_refl (good_spec ds hash B slots vis k(workerRes mode fuel pins missing ds hash '
                        'B slots vis k)).\n'],
 'SourceParallelCommit': ['Inductive '
                          'Mismatch:=PredictedCounter|MissingResult|ResultIndex|PredictedSlot|AndPin.\n',
                          'Inductive Outcome:=Verdict:CachedPending.Result '
                          'CachedInstallDriver.Accumulator->Outcome\n'
                          ' |Mispredicted:nat->nat->Mismatch->Outcome.\n',
                          'Fixpoint loop rest k i c fe pend:Outcome:=match rest with\n'
                          ' |[]=>Verdict(inr(CachedInstallDriver.mkAccumulator i fe pend))\n'
                          ' |d::rest=>match nth_error vis k with\n'
                          '   |Some v=>if v=?c then match nth_error replies k with\n'
                          "     |Some(Some k')=>if k'=?k then\n"
                          "       let r:=workerRes mode fuel pins missing ds hash B slots vis k' in\n"
                          "       if goodB ds hash B slots vis k' r then match r with\n"
                          '         |inl e=>Verdict(inl(CachedPending.CheckFailure e i))\n'
                          '         |inr(L,Q,vg)=>loop rest(S k)(S i)(c+length L)(SourceIndexDelta.pushDelta '
                          'L Q fe)(pushPending pend i c vg)\n'
                          '         end\n'
                          '       else if SourcePins.andPinOk d then Mispredicted k i PredictedSlot\n'
                          '       else match CachedInstallDriver.declStep(immediate mode fuel '
                          'pins)(CachedInstallDriver.mkAccumulator i fe pend)d with\n'
                          '         |inl e=>Verdict(inl e)|inr _=>Mispredicted k i AndPin end\n'
                          '       else Mispredicted k i ResultIndex\n'
                          '     |_=>Mispredicted k i MissingResult end\n'
                          '     else Mispredicted k i PredictedCounter\n'
                          '   |None=>Mispredicted k i PredictedCounter end end.\n',
                          'Definition run:=loop ds 0 0 0(SourceIndex.make Env_empty)[].\n'],
 'SourceParallelPool': ['Inductive Failure:=PredictionFailure(k '
                        'i:nat)(reason:SourceParallelCommit.Mismatch)\n'
                        ' |CheckFailure(reason:CachedPending.Failure).\n',
                        'Definition executed mode fuel pins missing ds hash B slots vis replies '
                        'streams:option(Failure+Env):=\n'
                        ' match SourceParallelCommit.run mode fuel pins missing ds hash B slots vis replies '
                        'with\n'
                        ' |SourceParallelCommit.Mispredicted k i why=>Some(inl(PredictionFailure k i why))\n'
                        ' |SourceParallelCommit.Verdict(inl err)=>Some(inl(CheckFailure err))\n'
                        ' |SourceParallelCommit.Verdict(inr p)=>match CachedPoolExecution.run '
                        'mode(CachedInstallDriver.environment p)\n'
                        '   (CachedInstallDriver.pendingChecks p)streams with\n'
                        '   |None=>None|Some(inl err)=>Some(inl(CheckFailure err))\n'
                        '   |Some(inr _)=>Some(inr(SourceIndex.environment(CachedInstallDriver.environment '
                        'p)))end end.\n'],
 'SourceParallelFrontend': ['Inductive '
                            'Failure:=ParseFailure(reason:ExportLocated.Failure)|ParallelFailure(reason:SourceParallelPool.Failure).\n',
                            'Definition checkResult(r:SourceParallelPool.Failure+Env):Failure+Env:=match r '
                            'with\n'
                            ' |inl err=>inl(ParallelFailure err)|inr out=>inr out end.\n',
                            'Definition executedPrepared mode pins ds missing hash B slots vis replies '
                            'streams:=\n'
                            ' SourceParallelPool.executed mode CoreKnot.checkFuel pins '
                            'missing(SourcePreparation.prepare SourcePreludeParse.declarations ds)\n'
                            ' hash B slots vis replies streams.\n',
                            'Definition executed mode pins(parsed:ExportLocated.Result(list '
                            'Declaration))missing hash B slots vis replies streams:\n'
                            ' option(Failure+Env):=match parsed with\n'
                            ' |inl err=>Some(inl(ParseFailure err))\n'
                            ' |inr ds=>option_map checkResult(executedPrepared mode pins ds missing hash B '
                            'slots vis replies streams)end.\n']}
ENDPOINTS = ['SourceRecordCommit.exact_step',
 'SourceWorkerResult.good_spec',
 'SourceWorkerCommit.accepted',
 'SourceParallelCommitCorrect.matches',
 'SourceParallelCommitCorrect.run_result',
 'SourceBuiltParallelCommit.run',
 'SourceParallelPool.accepted',
 'SourceParallelFrontend.input',
 'SourceCompleteParallel.model_exists',
 'SourceCompleteParallel.no_false_constant',
 'SourceCompleteParallel.checker']
SCOPE = ('Every actual worker install result now commits to exactly the serial declaration step, for successes and '
 'rejections across all records including general inductives and quotients. The actual '
 'workerRes/slotOfRes/goodB computations and proof-carrying result packet are implemented. The finite '
 'ordered commit-loop control flow checks predicted counters, observed result indices, computed good flags '
 'and And pins, preserves bounded/agreed views after checked slot commits, and proves every returned verdict '
 'equals the serial install fold. Inputs are finite observed reply indices, not supplied worker results or '
 'success proofs. Actual shard construction discharges base injectivity. The exact owner input and pinned '
 'prelude, this finite parallel phase A, and actual finite pooled phase B now reach the constructed '
 'foundation, no-false-constant and cached-checker soundness endpoints. Mispredictions, incomplete pool '
 'observations and foundational metatheory parameters remain explicit; the unreachable-worker diagnostic '
 'payload is abstracted by a parameter. Prediction correctness/misprediction exclusion, native worker '
 'observation/publication provenance, hashing, thunk blocking, synchronization, runtime and compiler linkage '
 'remain open.')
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
