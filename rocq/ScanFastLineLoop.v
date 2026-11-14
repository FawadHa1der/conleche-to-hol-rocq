(** Direct Fast.lean scanLineLoop: grouped key dispatch, exact duplicate checks,
    concrete payload readers, and original error/progress branch order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanFastKey ScanFastKeyWord ScanFastKeyWordProof
 ScanCursorNumber ScanCursorWord ScanCursorValue ScanCursorNumNameWord ScanCursorObject ScanCursorObjectReaders ScanCursorLineControl ScanCursorPayload
 ScanCursorNatList ScanCursorNatListWord ScanCursorQuotedNat ScanFastString ScanFastStringWord ScanCursorBraced ScanCursorBracedWord ScanCursorHeader
 ScanCursorStrName ScanCursorStrNameWord ScanCursorNumName ScanCursorAppExpr ScanCursorAppExprWord ScanCursorLamExpr ScanCursorLamExprWord ScanCursorForallExpr ScanCursorForallExprWord ScanCursorLetExpr ScanCursorLetExprWord ScanCursorConstExpr ScanCursorConstExprWord ScanCursorProjExpr ScanCursorProjExprWord
 ScanCursorAxiomDecl ScanCursorAxiomDeclWord ScanCursorDefDecl ScanCursorDefDeclWord ScanCursorThmDecl ScanCursorThmDeclWord ScanCursorOpaqueDecl ScanCursorOpaqueDeclWord ScanCursorQuotDecl ScanCursorQuotDeclWord ScanCursorIndDecl ScanCursorIndDeclWord.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanFastLineLoop.
Fixpoint loopFuel(fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(idxKind idx:nat)(pl:LinePayload):Result LineRec:=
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
Theorem loop_spec:forall fuel b i want idxKind idx pl,
 loopFuel fuel b i want idxKind idx pl=
 ScanCursorLineControl.loopFuel ScanCursorPayload.readers fuel b i want idxKind idx pl.
Proof.
 induction fuel as[|fuel ih];intros b i want idxKind idx pl;[reflexivity|].
 cbn[loopFuel ScanCursorLineControl.loopFuel];destruct(i<?length b);[|reflexivity].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih|].
 destruct(ScanCursor.byteAt b i=?125);[reflexivity|].
 destruct(ScanCursor.byteAt b i=?44);[destruct want;[reflexivity|apply ih]|].
 destruct(ScanCursor.byteAt b i=?34);[|reflexivity].
 destruct want;cbn[negb];[|reflexivity].
 destruct(ScanCursorKey.keyEnd b(i+1)=?0);[reflexivity|].
 destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i);[reflexivity|].
 destruct(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1)));try reflexivity.
 all: cbn[Scan.indexKey ScanCursorLineControl.kind ScanCursorPayload.readers ScanCursorPayload.levelPair ScanCursorObject.mapResult ScanCursorObjectReaders.natural ScanCursorHeader.scanHeader].
 all: try unfold ScanCursorObjectReaders.natural.
 all: try unfold ScanCursorPayload.levelPair.
 all: try unfold ScanCursorHeader.scanHeader.
 all: try unfold ScanCursorObject.mapResult.
 all: repeat (match goal with
 | |-context[if ?test then _ else _]=>let E:=fresh "test" in destruct test eqn:E
 | |-context[ScanCursorNatList.scanNatList ?b ?i]=>destruct(ScanCursorNatList.scanNatList b i)
 | |-context[ScanCursorStrName.scanStrName ?b ?i]=>destruct(ScanCursorStrName.scanStrName b i)
 | |-context[ScanCursorNumName.scanNumName ?b ?i]=>destruct(ScanCursorNumName.scanNumName b i)
 | |-context[ScanCursorAppExpr.scanAppExpr ?b ?i]=>destruct(ScanCursorAppExpr.scanAppExpr b i)
 | |-context[ScanCursorLamExpr.scanLamExpr ?b ?i]=>destruct(ScanCursorLamExpr.scanLamExpr b i)
 | |-context[ScanCursorForallExpr.scanForallExpr ?b ?i]=>destruct(ScanCursorForallExpr.scanForallExpr b i)
 | |-context[ScanCursorLetExpr.scanLetExpr ?b ?i]=>destruct(ScanCursorLetExpr.scanLetExpr b i)
 | |-context[ScanCursorConstExpr.scanConstExpr ?b ?i]=>destruct(ScanCursorConstExpr.scanConstExpr b i)
 | |-context[ScanCursorProjExpr.scanProjExpr ?b ?i]=>destruct(ScanCursorProjExpr.scanProjExpr b i)
 | |-context[ScanCursorQuotedNat.scanQuotedNat ?b ?i]=>destruct(ScanCursorQuotedNat.scanQuotedNat b i)
 | |-context[ScanFastString.scanString ?b ?i]=>destruct(ScanFastString.scanString b i)
 | |-context[ScanCursorAxiomDecl.scanAxiomDecl ?b ?i]=>destruct(ScanCursorAxiomDecl.scanAxiomDecl b i)
 | |-context[ScanCursorDefDecl.scanDefDecl ?b ?i]=>destruct(ScanCursorDefDecl.scanDefDecl b i)
 | |-context[ScanCursorThmDecl.scanThmDecl ?b ?i]=>destruct(ScanCursorThmDecl.scanThmDecl b i)
 | |-context[ScanCursorOpaqueDecl.scanOpaqueDecl ?b ?i]=>destruct(ScanCursorOpaqueDecl.scanOpaqueDecl b i)
 | |-context[ScanCursorQuotDecl.scanQuotDecl ?b ?i]=>destruct(ScanCursorQuotDecl.scanQuotDecl b i)
 | |-context[ScanCursorIndDecl.scanIndDecl ?b ?i]=>destruct(ScanCursorIndDecl.scanIndDecl b i)
 | |-context[match ?us with []=>_ | _::_=>_ end]=>destruct us as[|a[|d[|extra tail]]]
 end;cbn[ScanCursorObject.mapResult]);try reflexivity;try apply ih;try congruence.

Qed.
Theorem refines:forall b i want idxKind idx pl,idxKind<=3->
 erase b(scanLineLoop b i want idxKind idx pl)=Scan.run Scan.lineStep(skipn i b)(Scan.mkLineState want(ScanCursorLineControl.index idxKind idx)pl).
Proof. intros;unfold scanLineLoop;rewrite loop_spec;apply ScanCursorLineControl.loop_refines;[exact ScanCursorPayload.refines|assumption]. Qed.
End ScanFastLineLoop.
Print Assumptions ScanFastLineLoop.refines.
