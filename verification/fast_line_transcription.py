"""Paired direct Rocq syntax for the fixed, fully checked Fast line grammar."""
NATURAL = r'''Fixpoint loopFuel(fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(idxKind idx:nat)(pl:LinePayload):Result LineRec:=
 match fuel with |0=>Failure expectedComma i
 |S fuel=>if i<?length b then let c:=ScanCursor.byteAt b i in
 if Scan.isWs c then loopFuel fuel b(S i)wantMember idxKind idx pl
 else if c=?125 then
   if wantMember&&(negb(idxKind=?0)||negb(isAbsent pl))then Failure expectedKey i else
   match pl,idxKind with
   |LPName r,1=>Success(LRName idx r)(S i)
   |LPLevel r,2=>Success(LRLevel idx r)(S i)
   |LPExpr r,3=>Success(LRExpr idx r)(S i)
   |LPDecl d,0=>Success(LRDecl d)(S i)
   |LPHeader,0=>Success LRHeader(S i)
   |LPAbsent,_=>Failure missingKey i|_,_=>Failure mixedKeys i end
 else if c=?44 then
   if wantMember then Failure expectedKey i else loopFuel fuel b(S i)true idxKind idx pl
 else if c=?34 then
   if negb wantMember then Failure expectedComma i else
   let ke:=ScanCursorKey.keyEnd b(i+1)in let v:=ScanCursorValue.valueAt b i ke in
   if ke=?0 then Failure expectedKey i else if v=?i then Failure expectedColon i else
   let key:=ScanFastKey.keyAt b i(ke-(i+1))in match key with
   |kIn|kIl|kIe=>if negb(idxKind=?0)then Failure duplicateKey i else
     let e:=ScanCursorNumber.numEnd b v in if e=?v then Failure expectedNat v else
     if i<?e then loopFuel fuel b e false(match key with kIn=>1|kIl=>2|_=>3 end)(ScanCursorWord.readNatAt b v e)pl
     else Failure noProgress i
   |kBvar|kSort|kSucc|kParam=>if negb(isAbsent pl)then Failure duplicateKey i else
     let e:=ScanCursorNumber.numEnd b v in if e=?v then Failure expectedNat v else
     if i<?e then let n:=ScanCursorWord.readNatAt b v e in
       loopFuel fuel b e false idxKind idx(match key with kBvar=>LPExpr(ERBvar n)|kSort=>LPExpr(ERSort n)|kSucc=>LPLevel(LRSucc n)|_=>LPLevel(LRParam n)end)
     else Failure noProgress i
   |kMax|kImax=>if negb(isAbsent pl)then Failure duplicateKey i else
     match ScanCursorNatList.scanNatList b v with
     |Failure tag position=>Failure tag position
     |Success us e=>match us with
       |[a;d]=>if i<?e then loopFuel fuel b e false idxKind idx(LPLevel(match key with kMax=>LRMax a d|_=>LRIMax a d end))else Failure noProgress i
       |_=>Failure expectedList v end end
   |kStr|kNum=>if negb(isAbsent pl)then Failure duplicateKey i else
     match(match key with kStr=>ScanCursorStrName.scanStrName b v|_=>ScanCursorNumName.scanNumName b v end)with
     |Failure tag position=>Failure tag position
     |Success r e=>if i<?e then loopFuel fuel b e false idxKind idx(LPName r)else Failure noProgress i end
   |kApp|kLam|kForallE|kLetE|kConst|kProj=>if negb(isAbsent pl)then Failure duplicateKey i else
     match(match key with kApp=>ScanCursorAppExpr.scanAppExpr b v|kLam=>ScanCursorLamExpr.scanLamExpr b v|kForallE=>ScanCursorForallExpr.scanForallExpr b v|kLetE=>ScanCursorLetExpr.scanLetExpr b v|kConst=>ScanCursorConstExpr.scanConstExpr b v|_=>ScanCursorProjExpr.scanProjExpr b v end)with
     |Failure tag position=>Failure tag position
     |Success r e=>if i<?e then loopFuel fuel b e false idxKind idx(LPExpr r)else Failure noProgress i end
   |kNatVal=>if negb(isAbsent pl)then Failure duplicateKey i else
     match ScanCursorQuotedNat.scanQuotedNat b v with
     |Failure tag position=>Failure tag position
     |Success n e=>if i<?e then loopFuel fuel b e false idxKind idx(LPExpr(ERNatVal n))else Failure noProgress i end
   |kStrVal=>if negb(isAbsent pl)then Failure duplicateKey i else
     match ScanFastString.scanString b v with
     |Failure tag position=>Failure tag position
     |Success value e=>if i<?e then loopFuel fuel b e false idxKind idx(LPExpr(ERStrVal value))else Failure noProgress i end
   |kAxiom|kDef|kThm|kOpaque|kQuot|kInductive=>if negb(isAbsent pl)then Failure duplicateKey i else
     match(match key with kAxiom=>ScanCursorAxiomDecl.scanAxiomDecl b v|kDef=>ScanCursorDefDecl.scanDefDecl b v|kThm=>ScanCursorThmDecl.scanThmDecl b v|kOpaque=>ScanCursorOpaqueDecl.scanOpaqueDecl b v|kQuot=>ScanCursorQuotDecl.scanQuotDecl b v|_=>ScanCursorIndDecl.scanIndDecl b v end)with
     |Failure tag position=>Failure tag position
     |Success d e=>if i<?e then loopFuel fuel b e false idxKind idx(LPDecl d)else Failure noProgress i end
   |kMeta=>if negb(isAbsent pl)then Failure duplicateKey i else
     if negb(ScanCursor.byteAt b v=?123)then Failure expectedObject v else
     let e:=ScanCursorBraced.skipBraced b(v+1)0 in
     if e=?0 then Failure expectedObject v else
     if i<?e then loopFuel fuel b e false idxKind idx LPHeader else Failure noProgress i
   |_=>Failure unknownKey i end
 else Failure expectedComma i else Failure expectedComma i end.
Definition scanLineLoop(b:Bytes)(i:nat)(wantMember:bool)(idxKind idx:nat)(pl:LinePayload):Result LineRec:=
 loopFuel(length b-i)b i wantMember idxKind idx pl.
'''
READERS = [
 ('ScanCursorNatList','scanNatList'),('ScanCursorStrName','scanStrName'),('ScanCursorNumName','scanNumName'),
 ('ScanCursorAppExpr','scanAppExpr'),('ScanCursorLamExpr','scanLamExpr'),('ScanCursorForallExpr','scanForallExpr'),
 ('ScanCursorLetExpr','scanLetExpr'),('ScanCursorConstExpr','scanConstExpr'),('ScanCursorProjExpr','scanProjExpr'),
 ('ScanCursorQuotedNat','scanQuotedNat'),('ScanFastString','scanString')]+[
 ('ScanCursor'+x+'Decl','scan'+x+'Decl')for x in ['Axiom','Def','Thm','Opaque','Quot','Ind']]
def word():
 s=NATURAL.replace('Fixpoint loopFuel(fuel:nat)','Fixpoint loopFuel(width fuel:nat)').replace('loopFuel fuel','loopFuel width fuel').replace('loopFuel(length','loopFuel width(length').replace('Definition scanLineLoop(b:Bytes)','Definition scanLineLoop(width:nat)(b:Bytes)').replace('(S i)','((i+1)mod width)').replace('keyEnd b(i+1)','keyEnd b((i+1)mod width)').replace('ScanCursorValue.valueAt b','ScanCursorValue.valueAtWord width b').replace('ScanFastKey.keyAt b i(ke-(i+1))','ScanFastKeyWord.keyAt width b i(ScanCursorNumNameWord.sub width ke((i+1)mod width))').replace('ScanCursorBraced.skipBraced b(v+1)','ScanCursorBracedWord.skipBraced width b((v+1)mod width)')
 for m,f in READERS:
  wm,wf=(m,f+'Word')if m=='ScanCursorQuotedNat'else(m+'Word',f)
  s=s.replace(m+'.'+f+' b v',wm+'.'+wf+' width b v')
 return s
def library():
 return word().replace('ScanFastStringWord.scanString','ScanFastLibraryString.scanString').replace('ScanCursorStrNameWord.scanStrName','ScanFastLibraryStrName.scanStrName').replace('ScanCursorDefDeclWord.scanDefDecl','ScanFastLibraryDefDecl.scanDefDecl')
