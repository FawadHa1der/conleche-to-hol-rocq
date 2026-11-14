#!/usr/bin/env python3
"""Identity gate for reviewed owner stream and constructed foundation contracts."""
import hashlib,json
from pathlib import Path
from check_string_iteration_boundary import contains
ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS = {'upstream-con-leche/ConLeche/Driver/OwnerParse.lean': 'a903ea38a2af7c705432733f3e7b959fd7445fb7802a89a51af0803c6e75c656',
 'upstream-con-leche/ConLeche/Frontend/Stream.lean': '58a9dbd60b9ae17fd7ebfef42ca682234520152279eef8c33a0616109553f847'}
MODULES = ['ExportStateEquiv',
 'ExportStreamEquiv',
 'ExportSourceReached',
 'ExportRoundsFallbackState',
 'ExportOwnerFallback',
 'ExportOwnerRounds',
 'ExportOwnerAcceptedWindow',
 'ExportOwnerBegin',
 'ExportOwnerCommit',
 'ExportOwnerSerial',
 'ExportOwnerStream',
 'SourceOwnerFrontend',
 'SourceCompleteOwner']
SOURCE_CONTROLS = {'upstream-con-leche/ConLeche/Driver/OwnerParse.lean': {'serialChunks': 'def serialChunks (st : StateD) '
                                                                        '(carry : ByteArray) (lineNo total : '
                                                                        'Nat)\n'
                                                                        '    (hr : Reached st carry lineNo '
                                                                        'total) : List ByteArray →\n'
                                                                        "    Except ParseOutcome (Σ' (st : "
                                                                        'StateD) (carry : ByteArray) (lineNo '
                                                                        'total : Nat),\n'
                                                                        '      Reached st carry lineNo '
                                                                        'total)\n'
                                                                        '  | [] => .ok ⟨st, carry, lineNo, '
                                                                        'total, hr⟩\n'
                                                                        '  | x :: xs =>\n'
                                                                        '    match hs : chunkStep st carry '
                                                                        'lineNo total x with\n'
                                                                        '    | .error e => .error ⟨.error e, '
                                                                        'hr.error hs⟩\n'
                                                                        "    | .ok (st', carry', lineNo', "
                                                                        "total') =>\n"
                                                                        "      serialChunks st' carry' "
                                                                        "lineNo' total' (hr.step hs) xs",
                                                        'serialRest': 'def serialRest (h : IO.FS.Handle) (g '
                                                                      ': GSt) (hg : GOK g) (xs : List '
                                                                      'ByteArray) :\n'
                                                                      '    IO ParseOutcome := do\n'
                                                                      '  let st := (g.P.toState g.c '
                                                                      'g.ds).markLinear\n'
                                                                      '  have hr : Reached st .empty '
                                                                      'g.lineNo g.total := by\n'
                                                                      '    simp only [st, '
                                                                      'StateD.markLinear_eq]; exact '
                                                                      'hg.reached\n'
                                                                      '  match serialChunks st .empty '
                                                                      'g.lineNo g.total hr xs with\n'
                                                                      '  | .error r => return r\n'
                                                                      '  | .ok ⟨st, carry, lineNo, total, '
                                                                      'hr⟩ => serialLoop h chunkSize st '
                                                                      'carry lineNo total hr',
                                                        'fallback': 'def fallback (h : IO.FS.Handle) (bxs : '
                                                                    'Array Box) (cfg : Cfg) (g : GSt) (hg : '
                                                                    'GOK g)\n'
                                                                    '    (xs : List ByteArray) (pending : '
                                                                    'ByteArray) : IO ParseOutcome := do\n'
                                                                    '  stopAll bxs\n'
                                                                    '  cfg.fallbacks.modify (· + 1)\n'
                                                                    '  serialRest h g hg (if pending.isEmpty '
                                                                    'then xs else xs ++ [pending])',
                                                        'roundsLoop': 'partial def roundsLoop (bxs : Array '
                                                                      'Box) (P : Prior) (bs : Array '
                                                                      'ByteArray) (W : Win)\n'
                                                                      '    (hW : WinInv P bs.toList W) (nps '
                                                                      ': Array Nat) (r : Nat) :\n'
                                                                      "    IO (Option ((W : Win) ×' WinInv P "
                                                                      "bs.toList W ×' Nat)) := do\n"
                                                                      '  if nps.all (· == 0) then return '
                                                                      'some ⟨W, hW, r⟩\n'
                                                                      '  let mut ps : Array (Option '
                                                                      '(IO.Promise (ORes (RR × Nat) (RRQ P '
                                                                      'W)))) := Array.mkEmpty W.nc\n'
                                                                      '  for c in [0:W.nc] do\n'
                                                                      '    if nps.getD c 0 == 0 then ps := '
                                                                      'ps.push none\n'
                                                                      '    else\n'
                                                                      '      let p ← IO.Promise.new\n'
                                                                      '      sendTo bxs c (.round P W p)\n'
                                                                      '      ps := ps.push (some p)\n'
                                                                      '  let mut rs : Array (Option (ORes '
                                                                      '(RR × Nat) (RRQ P W))) := '
                                                                      'Array.mkEmpty W.nc\n'
                                                                      '  for p in ps do\n'
                                                                      '    match p with\n'
                                                                      '    | some p => rs := rs.push (some '
                                                                      '(← await p))\n'
                                                                      '    | none => rs := rs.push none\n'
                                                                      '  match gather bs rs (fun c => some '
                                                                      '⟨(idleRR W c, 0), fun b => idleRR_ok '
                                                                      'P W c b⟩) #[]\n'
                                                                      '      (fun _ h => absurd h '
                                                                      '(Nat.not_lt_zero _)) with\n'
                                                                      '  | none => return none\n'
                                                                      '  | some ⟨vs, _, hq⟩ =>\n'
                                                                      '    let rrs := vs.map (·.1)\n'
                                                                      '    if rrs.foldl (fun a o => a + '
                                                                      'o.prog) 0 == 0 then return none\n'
                                                                      '    if hn : rrs.size = W.nc then\n'
                                                                      '      roundsLoop bxs P bs (W.setLate '
                                                                      'rrs) (hW.setLate rrs hn fun c h hb => '
                                                                      'by\n'
                                                                      '        have := hq c (by simpa [rrs] '
                                                                      'using h) (by simpa using hb)\n'
                                                                      '        simpa [rrs, RRQ] using this) '
                                                                      '(vs.map (·.2)) (r + 1)\n'
                                                                      '    else return none',
                                                        'streamLoop': 'partial def streamLoop (bxs : Array '
                                                                      'Box) (h : IO.FS.Handle) (cfg : Cfg) '
                                                                      '(g : GSt) (hg : GOK g)\n'
                                                                      '    (bs : Array ByteArray) (rd : RdT) '
                                                                      ': IO ParseOutcome := do\n'
                                                                      '  let m := bs.size\n'
                                                                      '  if m == 0 then\n'
                                                                      "    -- the stream's end: the bytes "
                                                                      'after its last newline, if any, are\n'
                                                                      '    -- its final line, for the serial '
                                                                      'parse.  The read after an empty\n'
                                                                      '    -- window has no chunks '
                                                                      '(`readWin` returns fewer than asked '
                                                                      'only at\n'
                                                                      "    -- the stream's end); if it ever "
                                                                      'had, they go to the serial parse\n'
                                                                      '    -- too, never dropped.\n'
                                                                      '    let (nbs, pending, _) ← awaitRd '
                                                                      'rd\n'
                                                                      '    stopAll bxs\n'
                                                                      '    if nbs.isEmpty && pending.isEmpty '
                                                                      'then return ⟨.ok ⟨g.ds⟩, hg.finish⟩\n'
                                                                      '    else return ← serialRest h g hg '
                                                                      '(if pending.isEmpty then nbs.toList '
                                                                      'else nbs.toList ++ [pending])\n'
                                                                      '  let fall := fun (_ : Unit) => do\n'
                                                                      '    let (nbs, pending, _) ← awaitRd '
                                                                      'rd\n'
                                                                      '    fallback h bxs cfg g hg '
                                                                      '(bs.toList ++ nbs.toList) pending\n'
                                                                      '  -- round 0 of this window, on the '
                                                                      'owners, from the tables after the '
                                                                      'window before\n'
                                                                      '  let P := g.P\n'
                                                                      '  let c0 := g.c\n'
                                                                      '  let mut r0s : Array (IO.Promise '
                                                                      '(ORes (R0 × Nat × Nat) (R0Q P c0))) '
                                                                      ':= Array.mkEmpty m\n'
                                                                      '  for i in [0:m] do\n'
                                                                      '    let p ← IO.Promise.new\n'
                                                                      '    sendTo bxs i (.start P c0 i p)\n'
                                                                      '    r0s := r0s.push p\n'
                                                                      '  let os ← r0s.mapM fun p => return '
                                                                      'some (← await p)\n'
                                                                      '  let some ⟨vs, hsz, hq⟩ := gather bs '
                                                                      'os (fun _ => none) #[]\n'
                                                                      '      (fun _ h => absurd h '
                                                                      '(Nat.not_lt_zero _)) | return ← fall '
                                                                      '()\n'
                                                                      "  let os' := vs.map (·.1)\n"
                                                                      '  have hos : ∀ c (h : c < '
                                                                      "bs.toList.length), os'[c]'(by simp "
                                                                      "[os'] at h ⊢; omega) =\n"
                                                                      '      { round0 P c0 c (recsOf '
                                                                      'bs.toList[c]) with pend := #[] } := '
                                                                      'by\n'
                                                                      '    intro c hc\n'
                                                                      '    have := (hq c (by simp at hc; '
                                                                      'omega) (by simpa using hc)).1\n'
                                                                      "    simpa [os'] using this\n"
                                                                      "  -- the window's lines\n"
                                                                      '  let nl := (vs.toList.map '
                                                                      '(·.2.2)).sum\n'
                                                                      '  have hnl : nl = (bs.toList.map fun '
                                                                      'b => (recsOf b).size).sum := by\n'
                                                                      '    simp only [nl]\n'
                                                                      '    congr 1\n'
                                                                      '    apply List.ext_getElem (by simp '
                                                                      '[hsz])\n'
                                                                      '    intro c h1 h2\n'
                                                                      '    simp only [List.getElem_map, '
                                                                      'Array.getElem_toList]\n'
                                                                      '    exact (hq c (by simpa using h1) '
                                                                      '(by simpa using h2)).2\n'
                                                                      "  let W := Win.ofRound0 c0 os'\n"
                                                                      "  if ha : after0 W os' then\n"
                                                                      '    have hW : WinInv P bs.toList W := '
                                                                      "winInv_ofRound0 (by simp [os', hsz]) "
                                                                      'hos ha\n'
                                                                      '    let some ⟨W, hW, nr⟩ ← roundsLoop '
                                                                      'bxs P bs W hW (vs.map (·.2.1)) 0 | '
                                                                      'return ← fall ()\n'
                                                                      '    cfg.windows.modify (· + 1); '
                                                                      'cfg.rounds.modify (· + nr)\n'
                                                                      '    -- the pages after the window, a '
                                                                      'slice per owner, and its records\n'
                                                                      '    let mut fps : Array (IO.Promise '
                                                                      '(ORes FinPart (FinOK P W m))) := '
                                                                      'Array.mkEmpty m\n'
                                                                      '    for j in [0:m] do\n'
                                                                      '      let p ← IO.Promise.new\n'
                                                                      '      sendTo bxs j (.finish P W m j '
                                                                      'p)\n'
                                                                      '      fps := fps.push p\n'
                                                                      "    -- meanwhile the next window's "
                                                                      'chunks go to their owners, and the\n'
                                                                      '    -- window after it is read\n'
                                                                      '    let (nbs, pending, eof) ← awaitRd '
                                                                      'rd\n'
                                                                      "    let rd' ← spawnRead h cfg.csz "
                                                                      'bxs.size pending eof\n'
                                                                      '    for j in [0:nbs.size] do\n'
                                                                      '      sendTo bxs j (.chunk nbs[j]!)\n'
                                                                      '    let fs ← fps.mapM fun p => return '
                                                                      'some (← await p)\n'
                                                                      '    let fallN := fun (_ : Unit) => '
                                                                      'do\n'
                                                                      "      let (nbs', pending', _) ← "
                                                                      "awaitRd rd'\n"
                                                                      '      fallback h bxs cfg g hg '
                                                                      '(bs.toList ++ nbs.toList ++ '
                                                                      "nbs'.toList) pending'\n"
                                                                      '    let some ⟨ps, hpsz, hpq⟩ := '
                                                                      'gather bs fs (fun _ => none) #[]\n'
                                                                      '        (fun _ h => absurd h '
                                                                      '(Nat.not_lt_zero _)) | fallN ()\n'
                                                                      '    let tot := (bs.toList.map '
                                                                      'ByteArray.size).sum\n'
                                                                      '    if hm : 0 < m ∧ W.c0 = g.c ∧ '
                                                                      'g.total + tot < USize.size then\n'
                                                                      "      have hm' : ps.size = "
                                                                      'bs.toList.length := by simpa using '
                                                                      'hpsz\n'
                                                                      '      have hps : ∀ c (h : c < '
                                                                      'ps.size) (hb : c < '
                                                                      'bs.toList.length),\n'
                                                                      '          FinOK g.P W ps.size c '
                                                                      'bs.toList[c] ps[c] := by\n'
                                                                      '        intro c h hb; rw [hpsz]; '
                                                                      'simpa using hpq c h (by simpa using '
                                                                      'hb)\n'
                                                                      "      have hg' := GOK.window hg hW "
                                                                      "hm.2.1 hm' (by simpa [m] using hm.1) "
                                                                      'hps hm.2.2\n'
                                                                      "      let g' : GSt := ⟨g.P.setFrom W "
                                                                      '(joinN ps) (joinL ps) (joinE ps), '
                                                                      'W.cEnd,\n'
                                                                      '        g.ds ++ joinD ps, g.lineNo + '
                                                                      'nl, g.total + tot⟩\n'
                                                                      "      streamLoop bxs h cfg g' (by "
                                                                      "simp only [g', hnl, tot]; exact hg') "
                                                                      "nbs rd'\n"
                                                                      '    else fallN ()\n'
                                                                      '  else fall ()',
                                                        'parseExportStreamOInfo': 'def '
                                                                                  'parseExportStreamOInfo '
                                                                                  '(path : System.FilePath) '
                                                                                  '(jobs : Nat) (csz : '
                                                                                  'USize)\n'
                                                                                  '    (noMark : Bool) : IO '
                                                                                  '(ParseOutcome × Nat × Nat '
                                                                                  '× Nat) := do\n'
                                                                                  '  let h ← IO.FS.Handle.mk '
                                                                                  'path .read\n'
                                                                                  '  let cfg : Cfg := ⟨csz, '
                                                                                  'noMark, ← IO.mkRef 0, ← '
                                                                                  'IO.mkRef 0, ← IO.mkRef '
                                                                                  '0⟩\n'
                                                                                  '  let mut bxs : Array Box '
                                                                                  ':= #[]\n'
                                                                                  '  for _ in [0:max 1 jobs] '
                                                                                  'do\n'
                                                                                  '    let b ← Box.new\n'
                                                                                  '    let _ ← IO.asTask '
                                                                                  '(prio := .dedicated) '
                                                                                  '(ownerLoop b noMark none '
                                                                                  'none .none)\n'
                                                                                  '    bxs := bxs.push b\n'
                                                                                  '  -- the owners are '
                                                                                  'stopped however the parse '
                                                                                  'ends: an IO error (a '
                                                                                  'read\n'
                                                                                  '  -- that fails, a '
                                                                                  'dropped promise) '
                                                                                  'propagates instead of '
                                                                                  'leaving them\n'
                                                                                  '  -- blocked, which would '
                                                                                  'keep the process from '
                                                                                  'exiting\n'
                                                                                  '  let r ← tryFinally (do\n'
                                                                                  '      let (bs, pending, '
                                                                                  'eof) ← readWin h csz '
                                                                                  'bxs.size #[] .empty '
                                                                                  'false\n'
                                                                                  '      for i in '
                                                                                  '[0:bs.size] do\n'
                                                                                  '        sendTo bxs i '
                                                                                  '(.chunk bs[i]!)\n'
                                                                                  '      let rd ← spawnRead '
                                                                                  'h csz bxs.size pending '
                                                                                  'eof\n'
                                                                                  '      streamLoop bxs h '
                                                                                  'cfg .init GOK.init bs '
                                                                                  'rd)\n'
                                                                                  '    (stopAll bxs)\n'
                                                                                  '  return (r, ← '
                                                                                  'cfg.fallbacks.get, ← '
                                                                                  'cfg.windows.get, ← '
                                                                                  'cfg.rounds.get)'},
 'upstream-con-leche/ConLeche/Frontend/Stream.lean': {'Reached': 'def Reached (st : StateD) (carry : '
                                                                 'ByteArray) (lineNo total : Nat) : Prop :=\n'
                                                                 '  ∃ done : List ByteArray, ∀ rest : List '
                                                                 'ByteArray,\n'
                                                                 '    parseChunks (done ++ rest) = '
                                                                 'parseChunks.go st carry lineNo total rest'}}
ROCQ_CONTROLS = {'ExportStateEquiv': ['Record Equiv(a b:StateD):Prop:=mkEquiv{\n'
                      ' names:forall j,table_get(st_names a)j=table_get(st_names b)j;\n'
                      ' levels:forall j,table_get(st_levels a)j=table_get(st_levels b)j;\n'
                      ' expressions:forall j,table_get(st_exprs a)j=table_get(st_exprs b)j;\n'
                      ' declarations:st_decls a=st_decls b}.\n',
                      'Definition Rel E A B(R:A->B->Prop)(a:E+A)(b:E+B):Prop:=match a,b with\n'
                      ' |inl e,inl f=>e=f|inr x,inr y=>R x y|_,_=>False end.\n'],
 'ExportStreamEquiv': ['Definition FeedRel(x y:StateD*nat*nat):Prop:=match x,y with(a,n,i),(b,m,j)=>Equiv a '
                       'b/\\n=m/\\i=j end.\n',
                       'Definition StepRel(x y:StateD*list nat*nat*nat):Prop:=match x,y '
                       'with(a,c,n,t),(b,d,m,u)=>Equiv a b/\\c=d/\\n=m/\\t=u end.\n',
                       'Definition observe(result:ExportLocated.Result StateD):ExportLocated.Result(list '
                       'Declaration):=match result with inl e=>inl e|inr st=>inr(st_decls st)end.\n'],
 'ExportSourceReached': ['Definition Reached width st carry number total:Prop:=exists done,forall rest,\n'
                         ' ExportStreamEquiv.observe(ExportFastDriver.parseChunksAt width(done++rest))=\n'
                         ' ExportStreamEquiv.observe(ExportFastDriver.chunks width st carry number total '
                         'rest).\n'],
 'ExportOwnerFallback': ['Definition state g:=ExportRoundsToTable.toState(ExportRoundsGlobal.prior '
                         'g)(ExportRoundsGlobal.counters g)(ExportRoundsGlobal.declarations g).\n'],
 'ExportOwnerRounds': ['Definition ready nps:=forallb(fun n=>n=?0)nps.\n',
                       'Inductive '
                       'Decision:=Done(W:ExportRoundsWindow.Win)(rounds:nat)|Failed|More(W:ExportRoundsWindow.Win)(pending:list '
                       'nat)(rounds:nat).\n',
                       'Definition step defaults width P bs W nps r replies:=\n'
                       ' if ready nps then Done W r else\n'
                       ' match ExportOwnerGather.go ExportOwnerRound.Payload(ExportOwnerRound.RRQ defaults '
                       'width P W)bs replies(ExportOwnerCollected.idleDefault defaults width P W)[]with\n'
                       ' |None=>Failed|Some vs=>let rrs:=map fst vs in\n'
                       ' if fold_left(fun a o=>a+ExportRoundsLater.progress o)rrs 0=?0 then Failed else\n'
                       ' if length rrs=?ExportRoundsWindow.chunks W then More(ExportRoundsAssembly.setWindow '
                       'W rrs)(map snd vs)(S r)else Failed end.\n',
                       'Definition Good defaults width P bs W decision:=match decision with\n'
                       ' |Failed=>True|Done next _|More next _ _=>WinInv defaults width P bs '
                       'next/\\ExportRoundsWindow.c0 next=ExportRoundsWindow.c0 W end.\n',
                       'Inductive Runs defaults width P bs:ExportRoundsWindow.Win->list '
                       'nat->nat->option(ExportRoundsWindow.Win*nat)->Prop:=\n'
                       " |done:forall W nps r replies next r',step defaults width P bs W nps r replies=Done "
                       "next r'->Runs defaults width P bs W nps r(Some(next,r'))\n"
                       ' |failed:forall W nps r replies,step defaults width P bs W nps r '
                       'replies=Failed->Runs defaults width P bs W nps r None\n'
                       " |more:forall W nps r replies next ps r' result,step defaults width P bs W nps r "
                       "replies=More next ps r'->\n"
                       "  Runs defaults width P bs next ps r' result->Runs defaults width P bs W nps r "
                       'result.\n'],
 'ExportOwnerAcceptedWindow': ['Definition lineCount(vs:list ExportOwnerStart.Payload):=fold_right Nat.add '
                               '0(map(fun x=>snd(snd x))vs).\n',
                               'Definition next(width:nat)g bs W vs '
                               'ps:=mkGSt(ExportRoundsFinishing.published(prior g)W '
                               'ps)(ExportRoundsWindow.cEnd W)\n'
                               ' (declarations g++ExportRoundsFinishing.joinD ps)(lineNo g+lineCount '
                               'vs)(total g+ExportRoundsByteWindow.byteSize bs).\n'],
 'ExportOwnerBegin': ['Definition gather defaults width P c bs replies:=ExportOwnerGather.go '
                      'ExportOwnerStart.Payload\n'
                      ' (ExportOwnerStart.R0Q defaults width P c)bs replies(fun _=>None)[].\n',
                      'Definition zero defaults c(vs:list '
                      'ExportOwnerStart.Payload):=ExportRoundsAssembly.ofRound0 defaults c(map fst vs).\n',
                      'Definition guard defaults c vs:=ExportRoundsAssembly.after0(zero defaults c vs)(map '
                      'fst vs).\n',
                      'Definition rounds defaults width P c bs vs result:=ExportOwnerRounds.Runs defaults '
                      'width P bs(zero defaults c vs)\n'
                      ' (map(fun x=>fst(snd x))vs)0 result.\n',
                      'Inductive Runs defaults width P c bs:option(list '
                      'ExportOwnerStart.Payload*ExportRoundsWindow.Win*nat)->Prop:=\n'
                      ' |missing:forall replies,gather defaults width P c bs replies=None->Runs defaults '
                      'width P c bs None\n'
                      ' |rejected:forall replies vs,gather defaults width P c bs replies=Some vs->guard '
                      'defaults c vs=false->Runs defaults width P c bs None\n'
                      ' |stalled:forall replies vs,gather defaults width P c bs replies=Some vs->guard '
                      'defaults c vs=true->\n'
                      '   rounds defaults width P c bs vs None->Runs defaults width P c bs None\n'
                      ' |completed:forall replies vs W nr,gather defaults width P c bs replies=Some '
                      'vs->guard defaults c vs=true->\n'
                      '   rounds defaults width P c bs vs(Some(W,nr))->Runs defaults width P c '
                      'bs(Some(vs,W,nr)).\n'],
 'ExportOwnerCommit': ['Definition guard width g bs W:=(0<?length '
                       'bs)&&ExportRoundsCounters.beq(ExportRoundsWindow.c0 W)(counters g)&&\n'
                       ' (total g+ExportRoundsByteWindow.byteSize bs<?width).\n',
                       'Definition run defaults width g bs vs W replies:option GSt:=\n'
                       ' match ExportOwnerGather.go '
                       'ExportRoundsFinishing.FinPart(ExportRoundsFinishing.FinOK defaults width(prior '
                       'g)W(length bs))bs replies(fun _=>None)[]with\n'
                       ' |None=>None|Some ps=>if guard width g bs W then Some(ExportOwnerAcceptedWindow.next '
                       'width g bs W vs ps)else None end.\n'],
 'ExportOwnerSerial': ['Inductive Runs width g buffers:ExportLocated.Result(list Declaration)->Prop:=\n'
                       ' |failed:forall err,ExportSerialChunks.run width(ExportOwnerFallback.state '
                       'g)[](lineNo g)(total g)buffers=inl err->Runs width g buffers(inl err)\n'
                       ' |rest:forall next tail m u reads result,\n'
                       '   ExportSerialChunks.run width(ExportOwnerFallback.state g)[](lineNo g)(total '
                       'g)buffers=inr(next,tail,m,u)->\n'
                       '   ExportSerialTrace.Runs width next tail m u reads result->Runs width g '
                       'buffers(ExportStreamEquiv.observe result).\n'],
 'ExportOwnerStream': ['Inductive Runs defaults width:GSt->list(list nat)->ExportLocated.Result(list '
                       'Declaration)->Prop:=\n'
                       ' |done:forall g,Runs defaults width g[](inr(declarations g))\n'
                       ' |empty_rest:forall g nbs pending result,ExportSerialChunks.fallback nbs '
                       'pending<>[]->\n'
                       '   ExportOwnerSerial.Runs width g(ExportSerialChunks.fallback nbs '
                       'pending)result->Runs defaults width g[]result\n'
                       ' |begin_fallback:forall g bs nbs pending result,bs<>[]->\n'
                       '   ExportOwnerBegin.Runs defaults width(prior g)(counters g)bs None->\n'
                       '   ExportOwnerSerial.Runs width '
                       'g(ExportSerialChunks.fallback(bs++nbs)pending)result->Runs defaults width g bs '
                       'result\n'
                       " |finish_fallback:forall g bs vs W nr replies nbs nbs' pending' result,bs<>[]->\n"
                       '   ExportOwnerBegin.Runs defaults width(prior g)(counters g)bs(Some(vs,W,nr))->\n'
                       '   ExportOwnerCommit.run defaults width g bs vs W replies=None->\n'
                       '   ExportOwnerSerial.Runs width '
                       "g(ExportSerialChunks.fallback((bs++nbs)++nbs')pending')result->Runs defaults width g "
                       'bs result\n'
                       ' |advance:forall g bs vs W nr replies next nbs result,bs<>[]->\n'
                       '   ExportOwnerBegin.Runs defaults width(prior g)(counters g)bs(Some(vs,W,nr))->\n'
                       '   ExportOwnerCommit.run defaults width g bs vs W replies=Some next->\n'
                       '   Runs defaults width next nbs result->Runs defaults width g bs result.\n'],
 'SourceOwnerFrontend': ['Definition run mode pins(parsed:ExportLocated.Result(list '
                         'Declaration)):SourceFastFrontend.Failure+Env:=match parsed with\n'
                         ' |inl err=>inl(SourceFastFrontend.ParseFailure err)\n'
                         ' |inr ds=>SourceFastFrontend.checkResult(SourceFastFrontend.prepared mode pins '
                         'SourcePreludeParse.declarations ds)end.\n']}
SCOPE = ('Exact source observable StateD equivalence preserves complete actual fast chunk outcomes and reconstructs '
 'published tables for serial fallback. Exact roundsLoop and streamLoop value-control traces follow gather, '
 'readiness, progress, after0, finish and publication guards, retaining every already-read fallback chunk in '
 'source order. Every finite normal-return owner trace from initial state produces the source ParseOutcome '
 'existential byte-parser contract. That actual declaration result feeds pinned-prelude preparation and the '
 'concrete cached checker, yielding a constructed model, no false constant and cached-checker soundness from '
 'primitive foundation parameters. No prior environment model or independent accepted-window certificate is '
 'supplied. Read-window/task values and source proof-carrying owner replies remain trace inputs; native '
 'mailbox/promise/IO scheduling, exceptions, compiler execution and whole-file input provenance remain '
 'separate.')
def main():
    for p,h in PINS.items():
        assert sha(ROOT.parent/p)==h,p
        for body in SOURCE_CONTROLS[p].values():contains((ROOT.parent/p).read_text(),body)
    for m,bodies in ROCQ_CONTROLS.items():
        for body in bodies:contains((ROOT/'rocq'/f'{m}.v').read_text(),body)
    print(json.dumps({'status':'passed','source_files':PINS,'complete_source_controls':SOURCE_CONTROLS,
      'rocq_sources':{f'rocq/{m}.v':sha(ROOT/'rocq'/f'{m}.v')for m in MODULES},
      'endpoints':['ExportStateEquiv.line', 'ExportStreamEquiv.parse', 'ExportRoundsFallbackState.reached', 'ExportOwnerRounds.successful', 'ExportOwnerAcceptedWindow.accepted', 'ExportOwnerStream.initial', 'SourceCompleteOwner.model_exists', 'SourceCompleteOwner.no_false_constant', 'SourceCompleteOwner.checker'],'scope':SCOPE},indent=2))
if __name__=='__main__':main()
