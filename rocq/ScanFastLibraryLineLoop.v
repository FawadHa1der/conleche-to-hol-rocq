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
From ConLeche Require Import ScanFastLineLoop ScanFastEscapeBounds.
From ConLeche Require Import ScanFastLineLoopWord ScanFastLibraryString ScanFastLibraryStrName ScanFastLibraryDefDecl.
Module ScanFastLibraryLineLoop.
Fixpoint loopFuel(width fuel:nat)(b:Bytes)(i:nat)(wantMember:bool)(idxKind idx:nat)(pl:LinePayload):Result LineRec:=
 match fuel with |0=>Failure expectedComma i
 |S fuel=>if i<?length b then let c:=ScanCursor.byteAt b i in
 if Scan.isWs c then loopFuel width fuel b((i+1)mod width)wantMember idxKind idx pl
 else if c=?125 then
   if wantMember&&(negb(idxKind=?0)||negb(isAbsent pl))then Failure expectedKey i else
   match pl,idxKind with
   |LPName r,1=>Success(LRName idx r)((i+1)mod width)
   |LPLevel r,2=>Success(LRLevel idx r)((i+1)mod width)
   |LPExpr r,3=>Success(LRExpr idx r)((i+1)mod width)
   |LPDecl d,0=>Success(LRDecl d)((i+1)mod width)
   |LPHeader,0=>Success LRHeader((i+1)mod width)
   |LPAbsent,_=>Failure missingKey i|_,_=>Failure mixedKeys i end
 else if c=?44 then
   if wantMember then Failure expectedKey i else loopFuel width fuel b((i+1)mod width)true idxKind idx pl
 else if c=?34 then
   if negb wantMember then Failure expectedComma i else
   let ke:=ScanCursorKey.keyEnd b((i+1)mod width)in let v:=ScanCursorValue.valueAtWord width b i ke in
   if ke=?0 then Failure expectedKey i else if v=?i then Failure expectedColon i else
   let key:=ScanFastKeyWord.keyAt width b i(ScanCursorNumNameWord.sub width ke((i+1)mod width))in match key with
   |kIn|kIl|kIe=>if negb(idxKind=?0)then Failure duplicateKey i else
     let e:=ScanCursorNumber.numEnd b v in if e=?v then Failure expectedNat v else
     if i<?e then loopFuel width fuel b e false(match key with kIn=>1|kIl=>2|_=>3 end)(ScanCursorWord.readNatAt b v e)pl
     else Failure noProgress i
   |kBvar|kSort|kSucc|kParam=>if negb(isAbsent pl)then Failure duplicateKey i else
     let e:=ScanCursorNumber.numEnd b v in if e=?v then Failure expectedNat v else
     if i<?e then let n:=ScanCursorWord.readNatAt b v e in
       loopFuel width fuel b e false idxKind idx(match key with kBvar=>LPExpr(ERBvar n)|kSort=>LPExpr(ERSort n)|kSucc=>LPLevel(LRSucc n)|_=>LPLevel(LRParam n)end)
     else Failure noProgress i
   |kMax|kImax=>if negb(isAbsent pl)then Failure duplicateKey i else
     match ScanCursorNatListWord.scanNatList width b v with
     |Failure tag position=>Failure tag position
     |Success us e=>match us with
       |[a;d]=>if i<?e then loopFuel width fuel b e false idxKind idx(LPLevel(match key with kMax=>LRMax a d|_=>LRIMax a d end))else Failure noProgress i
       |_=>Failure expectedList v end end
   |kStr|kNum=>if negb(isAbsent pl)then Failure duplicateKey i else
     match(match key with kStr=>ScanFastLibraryStrName.scanStrName width b v|_=>ScanCursorNumNameWord.scanNumName width b v end)with
     |Failure tag position=>Failure tag position
     |Success r e=>if i<?e then loopFuel width fuel b e false idxKind idx(LPName r)else Failure noProgress i end
   |kApp|kLam|kForallE|kLetE|kConst|kProj=>if negb(isAbsent pl)then Failure duplicateKey i else
     match(match key with kApp=>ScanCursorAppExprWord.scanAppExpr width b v|kLam=>ScanCursorLamExprWord.scanLamExpr width b v|kForallE=>ScanCursorForallExprWord.scanForallExpr width b v|kLetE=>ScanCursorLetExprWord.scanLetExpr width b v|kConst=>ScanCursorConstExprWord.scanConstExpr width b v|_=>ScanCursorProjExprWord.scanProjExpr width b v end)with
     |Failure tag position=>Failure tag position
     |Success r e=>if i<?e then loopFuel width fuel b e false idxKind idx(LPExpr r)else Failure noProgress i end
   |kNatVal=>if negb(isAbsent pl)then Failure duplicateKey i else
     match ScanCursorQuotedNat.scanQuotedNatWord width b v with
     |Failure tag position=>Failure tag position
     |Success n e=>if i<?e then loopFuel width fuel b e false idxKind idx(LPExpr(ERNatVal n))else Failure noProgress i end
   |kStrVal=>if negb(isAbsent pl)then Failure duplicateKey i else
     match ScanFastLibraryString.scanString width b v with
     |Failure tag position=>Failure tag position
     |Success value e=>if i<?e then loopFuel width fuel b e false idxKind idx(LPExpr(ERStrVal value))else Failure noProgress i end
   |kAxiom|kDef|kThm|kOpaque|kQuot|kInductive=>if negb(isAbsent pl)then Failure duplicateKey i else
     match(match key with kAxiom=>ScanCursorAxiomDeclWord.scanAxiomDecl width b v|kDef=>ScanFastLibraryDefDecl.scanDefDecl width b v|kThm=>ScanCursorThmDeclWord.scanThmDecl width b v|kOpaque=>ScanCursorOpaqueDeclWord.scanOpaqueDecl width b v|kQuot=>ScanCursorQuotDeclWord.scanQuotDecl width b v|_=>ScanCursorIndDeclWord.scanIndDecl width b v end)with
     |Failure tag position=>Failure tag position
     |Success d e=>if i<?e then loopFuel width fuel b e false idxKind idx(LPDecl d)else Failure noProgress i end
   |kMeta=>if negb(isAbsent pl)then Failure duplicateKey i else
     if negb(ScanCursor.byteAt b v=?123)then Failure expectedObject v else
     let e:=ScanCursorBracedWord.skipBraced width b((v+1)mod width)0 in
     if e=?0 then Failure expectedObject v else
     if i<?e then loopFuel width fuel b e false idxKind idx LPHeader else Failure noProgress i
   |_=>Failure unknownKey i end
 else Failure expectedComma i else Failure expectedComma i end.
Definition scanLineLoop(width:nat)(b:Bytes)(i:nat)(wantMember:bool)(idxKind idx:nat)(pl:LinePayload):Result LineRec:=
 loopFuel width(length b-i)b i wantMember idxKind idx pl.
Theorem loopFuel_refines:forall fuel width b i want idxKind idx pl,length b<width->Forall(fun c=>c<256)b->
 loopFuel width fuel b i want idxKind idx pl=ScanFastLineLoopWord.loopFuel width fuel b i want idxKind idx pl.
Proof.
 induction fuel as[|fuel ih];intros width b i want idxKind idx pl size bytes;[reflexivity|].
 cbn[loopFuel ScanFastLineLoopWord.loopFuel].
 destruct(i<?length b);[|reflexivity].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih;assumption|].
 destruct(ScanCursor.byteAt b i=?125);[reflexivity|].
 destruct(ScanCursor.byteAt b i=?44);[destruct want;[reflexivity|apply ih;assumption]|].
 destruct(ScanCursor.byteAt b i=?34);[|reflexivity].
 destruct want;cbn[negb];[|reflexivity].
 destruct(ScanCursorKey.keyEnd b((i+1)mod width)=?0);[reflexivity|].
 destruct(ScanCursorValue.valueAtWord width b i(ScanCursorKey.keyEnd b((i+1)mod width))=?i);[reflexivity|].
 destruct(ScanFastKeyWord.keyAt width b i(ScanCursorNumNameWord.sub width(ScanCursorKey.keyEnd b((i+1)mod width))((i+1)mod width)));try(match goal with |-Failure ?t ?p=Failure ?t ?p=>reflexivity end).

 all: try match goal with |-context[ScanFastLibraryString.scanString ?w ?array ?start]=>rewrite(ScanFastLibraryString.refines w array start size bytes)end.
 all: try match goal with |-context[ScanFastLibraryStrName.scanStrName ?w ?array ?start]=>rewrite(ScanFastLibraryStrName.located_refines w array start size bytes)end.
 all: try match goal with |-context[ScanFastLibraryDefDecl.scanDefDecl ?w ?array ?start]=>rewrite(ScanFastLibraryDefDecl.located_refines w array start size bytes)end.
 all: repeat(match goal with
 | |-context[if ?test then _ else _]=>let E:=fresh "test"in destruct test eqn:E
 | |-context[match ScanFastKeyWord.keyAt ?w ?b ?i ?k with _=>_ end]=>destruct(ScanFastKeyWord.keyAt w b i k)
 | |-context[ScanCursorNatListWord.scanNatList ?w ?b ?i]=>destruct(ScanCursorNatListWord.scanNatList w b i)
 | |-context[ScanCursorStrNameWord.scanStrName ?w ?b ?i]=>destruct(ScanCursorStrNameWord.scanStrName w b i)
 | |-context[ScanCursorNumNameWord.scanNumName ?w ?b ?i]=>destruct(ScanCursorNumNameWord.scanNumName w b i)
 | |-context[ScanCursorAppExprWord.scanAppExpr ?w ?b ?i]=>destruct(ScanCursorAppExprWord.scanAppExpr w b i)
 | |-context[ScanCursorLamExprWord.scanLamExpr ?w ?b ?i]=>destruct(ScanCursorLamExprWord.scanLamExpr w b i)
 | |-context[ScanCursorForallExprWord.scanForallExpr ?w ?b ?i]=>destruct(ScanCursorForallExprWord.scanForallExpr w b i)
 | |-context[ScanCursorLetExprWord.scanLetExpr ?w ?b ?i]=>destruct(ScanCursorLetExprWord.scanLetExpr w b i)
 | |-context[ScanCursorConstExprWord.scanConstExpr ?w ?b ?i]=>destruct(ScanCursorConstExprWord.scanConstExpr w b i)
 | |-context[ScanCursorProjExprWord.scanProjExpr ?w ?b ?i]=>destruct(ScanCursorProjExprWord.scanProjExpr w b i)
 | |-context[ScanCursorQuotedNat.scanQuotedNatWord ?w ?b ?i]=>destruct(ScanCursorQuotedNat.scanQuotedNatWord w b i)
 | |-context[ScanFastStringWord.scanString ?w ?b ?i]=>destruct(ScanFastStringWord.scanString w b i)
 | |-context[ScanCursorAxiomDeclWord.scanAxiomDecl ?w ?b ?i]=>destruct(ScanCursorAxiomDeclWord.scanAxiomDecl w b i)
 | |-context[ScanCursorDefDeclWord.scanDefDecl ?w ?b ?i]=>destruct(ScanCursorDefDeclWord.scanDefDecl w b i)
 | |-context[ScanCursorThmDeclWord.scanThmDecl ?w ?b ?i]=>destruct(ScanCursorThmDeclWord.scanThmDecl w b i)
 | |-context[ScanCursorOpaqueDeclWord.scanOpaqueDecl ?w ?b ?i]=>destruct(ScanCursorOpaqueDeclWord.scanOpaqueDecl w b i)
 | |-context[ScanCursorQuotDeclWord.scanQuotDecl ?w ?b ?i]=>destruct(ScanCursorQuotDeclWord.scanQuotDecl w b i)
 | |-context[ScanCursorIndDeclWord.scanIndDecl ?w ?b ?i]=>destruct(ScanCursorIndDeclWord.scanIndDecl w b i)
 | |-context[match ?us with []=>_ | _::_=>_ end]=>destruct us as[|a[|d[|extra tail]]]
 end;cbn beta iota zeta);try(apply ih;assumption);try reflexivity;try congruence.
Qed.
Theorem located_refines:forall width b i want idxKind idx pl,length b<width->Forall(fun c=>c<256)b->
 scanLineLoop width b i want idxKind idx pl=ScanFastLineLoopWord.scanLineLoop width b i want idxKind idx pl.
Proof. intros;unfold scanLineLoop,ScanFastLineLoopWord.scanLineLoop;apply loopFuel_refines;assumption. Qed.
Theorem natural_refines:forall width b i want idxKind idx pl,length b<width->Forall(fun c=>c<256)b->
 scanLineLoop width b i want idxKind idx pl=ScanFastLineLoop.scanLineLoop b i want idxKind idx pl.
Proof. intros;rewrite located_refines by assumption;apply ScanFastLineLoopWord.located_refines;assumption. Qed.
Theorem list_refines:forall width b i want idxKind idx pl,length b<width->Forall(fun c=>c<256)b->idxKind<=3->
 erase b(scanLineLoop width b i want idxKind idx pl)=Scan.run Scan.lineStep(skipn i b)(Scan.mkLineState want(ScanCursorLineControl.index idxKind idx)pl).
Proof. intros;rewrite natural_refines by assumption;apply ScanFastLineLoop.refines;assumption. Qed.
End ScanFastLibraryLineLoop.
Print Assumptions ScanFastLibraryLineLoop.list_refines.
