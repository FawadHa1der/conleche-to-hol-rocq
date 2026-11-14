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
Module ScanFastLineLoopWord.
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
     match(match key with kStr=>ScanCursorStrNameWord.scanStrName width b v|_=>ScanCursorNumNameWord.scanNumName width b v end)with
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
     match ScanFastStringWord.scanString width b v with
     |Failure tag position=>Failure tag position
     |Success value e=>if i<?e then loopFuel width fuel b e false idxKind idx(LPExpr(ERStrVal value))else Failure noProgress i end
   |kAxiom|kDef|kThm|kOpaque|kQuot|kInductive=>if negb(isAbsent pl)then Failure duplicateKey i else
     match(match key with kAxiom=>ScanCursorAxiomDeclWord.scanAxiomDecl width b v|kDef=>ScanCursorDefDeclWord.scanDefDecl width b v|kThm=>ScanCursorThmDeclWord.scanThmDecl width b v|kOpaque=>ScanCursorOpaqueDeclWord.scanOpaqueDecl width b v|kQuot=>ScanCursorQuotDeclWord.scanQuotDecl width b v|_=>ScanCursorIndDeclWord.scanIndDecl width b v end)with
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
Theorem loopFuel_refines:forall fuel width b i want idxKind idx pl,length b<width->
 loopFuel width fuel b i want idxKind idx pl=ScanFastLineLoop.loopFuel fuel b i want idxKind idx pl.
Proof.
 induction fuel as[|fuel ih];intros width b i want idxKind idx pl size;[reflexivity|].
 cbn[loopFuel ScanFastLineLoop.loopFuel];destruct(i<?length b)eqn:inside;[|reflexivity].
 apply Nat.ltb_lt in inside;rewrite(Nat.mod_small(i+1)width)by lia;rewrite Nat.add_1_r.
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply ih;assumption|].
 destruct(ScanCursor.byteAt b i=?125);[reflexivity|].
 destruct(ScanCursor.byteAt b i=?44);[destruct want;[reflexivity|apply ih;assumption]|].
 destruct(ScanCursor.byteAt b i=?34);[|reflexivity].
 destruct want;cbn[negb];[|reflexivity].
 destruct(ScanCursorKey.keyEnd b(S i)=?0)eqn:key_failed;[reflexivity|].
 apply Nat.eqb_neq in key_failed;destruct(ScanCursorKey.keyEnd_bounds b(S i)key_failed)as[key_lo key_hi].
 rewrite ScanCursorValue.word_refines by assumption.
 destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(S i))=?i);[reflexivity|].
 rewrite ScanCursorNumNameWord.sub_exact by lia;rewrite ScanFastKeyWordProof.natural_refinement by lia.
 destruct(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(S i)-S i));try reflexivity.
  all: try rewrite ScanCursorNatListWord.located_refines by assumption.
 all: try rewrite ScanCursorStrNameWord.located_refines by assumption.
 all: try rewrite ScanCursorNumNameWord.located_refines by assumption.
 all: try rewrite ScanCursorAppExprWord.located_refines by assumption.
 all: try rewrite ScanCursorLamExprWord.located_refines by assumption.
 all: try rewrite ScanCursorForallExprWord.located_refines by assumption.
 all: try rewrite ScanCursorLetExprWord.located_refines by assumption.
 all: try rewrite ScanCursorConstExprWord.located_refines by assumption.
 all: try rewrite ScanCursorProjExprWord.located_refines by assumption.
 all: try rewrite ScanCursorQuotedNat.word_refines by assumption.
 all: try rewrite ScanFastStringWord.refines by assumption.
 all: try rewrite ScanCursorAxiomDeclWord.located_refines by assumption.
 all: try rewrite ScanCursorDefDeclWord.located_refines by assumption.
 all: try rewrite ScanCursorThmDeclWord.located_refines by assumption.
 all: try rewrite ScanCursorOpaqueDeclWord.located_refines by assumption.
 all: try rewrite ScanCursorQuotDeclWord.located_refines by assumption.
 all: try rewrite ScanCursorIndDeclWord.located_refines by assumption.
 all: repeat (match goal with
 | H:negb(ScanCursor.byteAt ?array ?v=?123)=false |-context[ScanCursorBracedWord.skipBraced ?w ?array((?v+1)mod ?w)0]=>
   let J:=fresh "value_inside" in assert(J:v<length array)by(apply ScanFastEscapeBounds.byte_nonzero;apply negb_false_iff,Nat.eqb_eq in H;rewrite H;discriminate);
   rewrite(Nat.mod_small(v+1)w)by lia;rewrite ScanCursorBracedWord.refines by assumption
 | |-context[if ?test then _ else _]=>let E:=fresh "test"in destruct test eqn:E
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
 end;cbn beta iota zeta);try reflexivity;try(apply ih;assumption);try congruence.
Qed.
Theorem located_refines:forall width b i want idxKind idx pl,length b<width->
 scanLineLoop width b i want idxKind idx pl=ScanFastLineLoop.scanLineLoop b i want idxKind idx pl.
Proof. intros;unfold scanLineLoop,ScanFastLineLoop.scanLineLoop;apply loopFuel_refines;assumption. Qed.
Theorem list_refines:forall width b i want idxKind idx pl,length b<width->idxKind<=3->
 erase b(scanLineLoop width b i want idxKind idx pl)=Scan.run Scan.lineStep(skipn i b)(Scan.mkLineState want(ScanCursorLineControl.index idxKind idx)pl).
Proof. intros;rewrite located_refines by assumption;apply ScanFastLineLoop.refines;assumption. Qed.
End ScanFastLineLoopWord.
Print Assumptions ScanFastLineLoopWord.list_refines.
