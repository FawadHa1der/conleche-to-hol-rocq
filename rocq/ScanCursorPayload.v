(** Exact composition of all source payload readers. The final theorem
    discharges every concrete reader; the top-level loop keeps source dispatch. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursorResult ScanCursorObject ScanCursorObjectReaders
 ScanCursorNatList ScanCursorNatListWord ScanCursorQuotedNat ScanFastString ScanFastStringWord ScanCursorHeader
 ScanCursorStrName ScanCursorStrNameWord ScanCursorNumName ScanCursorNumNameWord ScanCursorAppExpr ScanCursorAppExprWord ScanCursorLamExpr ScanCursorLamExprWord ScanCursorForallExpr ScanCursorForallExprWord ScanCursorLetExpr ScanCursorLetExprWord ScanCursorConstExpr ScanCursorConstExprWord ScanCursorProjExpr ScanCursorProjExprWord ScanCursorAxiomDecl ScanCursorAxiomDeclWord ScanCursorDefDecl ScanCursorDefDeclWord ScanCursorThmDecl ScanCursorThmDeclWord ScanCursorOpaqueDecl ScanCursorOpaqueDeclWord ScanCursorQuotDecl ScanCursorQuotDeclWord ScanCursorIndDecl ScanCursorIndDeclWord.
Import ListNotations ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module ScanCursorPayload.
Definition levelPair(imax:bool)(b:Bytes)(i:nat):Result LinePayload:=
 match ScanCursorNatList.scanNatList b i with
 |Failure tag position=>Failure tag position
 |Success [a;d] next=>Success(LPLevel(if imax then LRIMax a d else LRMax a d))next
 |Success _ _=>Failure expectedList i end.
Theorem levelPair_refines:forall imax b i,erase b(levelPair imax b i)=Scan.naiveLevelPair imax(skipn i b).
Proof.
 intros imax b i;unfold levelPair,Scan.naiveLevelPair.
 pose proof(ScanCursorNatList.refines b i)as reading.
 destruct(ScanCursorNatList.scanNatList b i)as[values next|tag position];cbn[erase]in reading;rewrite <-reading;[|reflexivity].
 destruct values as[|a[|d[|extra tail]]];reflexivity.
Qed.
Definition readers(key:Key):option(Bytes->nat->Result LinePayload):=match key with
 |kBvar=>Some(fun b i=>ScanCursorObject.mapResult(fun n=>LPExpr (ERBvar n))(ScanCursorObjectReaders.natural b i))
 |kSort=>Some(fun b i=>ScanCursorObject.mapResult(fun n=>LPExpr (ERSort n))(ScanCursorObjectReaders.natural b i))
 |kSucc=>Some(fun b i=>ScanCursorObject.mapResult(fun n=>LPLevel (LRSucc n))(ScanCursorObjectReaders.natural b i))
 |kParam=>Some(fun b i=>ScanCursorObject.mapResult(fun n=>LPLevel (LRParam n))(ScanCursorObjectReaders.natural b i))
 |kStr=>Some(fun b i=>ScanCursorObject.mapResult(fun r=>LPName r)(ScanCursorStrName.scanStrName b i))
 |kNum=>Some(fun b i=>ScanCursorObject.mapResult(fun r=>LPName r)(ScanCursorNumName.scanNumName b i))
 |kApp=>Some(fun b i=>ScanCursorObject.mapResult(fun r=>LPExpr r)(ScanCursorAppExpr.scanAppExpr b i))
 |kLam=>Some(fun b i=>ScanCursorObject.mapResult(fun r=>LPExpr r)(ScanCursorLamExpr.scanLamExpr b i))
 |kForallE=>Some(fun b i=>ScanCursorObject.mapResult(fun r=>LPExpr r)(ScanCursorForallExpr.scanForallExpr b i))
 |kLetE=>Some(fun b i=>ScanCursorObject.mapResult(fun r=>LPExpr r)(ScanCursorLetExpr.scanLetExpr b i))
 |kConst=>Some(fun b i=>ScanCursorObject.mapResult(fun r=>LPExpr r)(ScanCursorConstExpr.scanConstExpr b i))
 |kProj=>Some(fun b i=>ScanCursorObject.mapResult(fun r=>LPExpr r)(ScanCursorProjExpr.scanProjExpr b i))
 |kNatVal=>Some(fun b i=>ScanCursorObject.mapResult(fun n=>LPExpr (ERNatVal n))(ScanCursorQuotedNat.scanQuotedNat b i))
 |kStrVal=>Some(fun b i=>ScanCursorObject.mapResult(fun value=>LPExpr (ERStrVal value))(ScanFastString.scanString b i))
 |kAxiom=>Some(fun b i=>ScanCursorObject.mapResult(fun d=>LPDecl d)(ScanCursorAxiomDecl.scanAxiomDecl b i))
 |kDef=>Some(fun b i=>ScanCursorObject.mapResult(fun d=>LPDecl d)(ScanCursorDefDecl.scanDefDecl b i))
 |kThm=>Some(fun b i=>ScanCursorObject.mapResult(fun d=>LPDecl d)(ScanCursorThmDecl.scanThmDecl b i))
 |kOpaque=>Some(fun b i=>ScanCursorObject.mapResult(fun d=>LPDecl d)(ScanCursorOpaqueDecl.scanOpaqueDecl b i))
 |kQuot=>Some(fun b i=>ScanCursorObject.mapResult(fun d=>LPDecl d)(ScanCursorQuotDecl.scanQuotDecl b i))
 |kInductive=>Some(fun b i=>ScanCursorObject.mapResult(fun d=>LPDecl d)(ScanCursorIndDecl.scanIndDecl b i))
 |kMax=>Some(levelPair false)|kImax=>Some(levelPair true)
 |kMeta=>Some ScanCursorHeader.scanHeader|_=>None end.
Theorem refines:forall key,match readers key,Scan.payloadParser key with
 |Some current,Some old=>forall b i,erase b(current b i)=old(skipn i b)
 |None,None=>True|_,_=>False end.
Proof.
 intro key;destruct key;cbn[readers Scan.payloadParser];try exact I;intros b i.
 all: try(apply levelPair_refines).
 all: try(apply ScanCursorHeader.refines).
 all: rewrite ScanCursorObject.map_erase.
 all: first[rewrite ScanCursorObjectReaders.natural_refines;reflexivity|rewrite ScanCursorStrName.refines;reflexivity|rewrite ScanCursorNumName.refines;reflexivity|rewrite ScanCursorAppExpr.refines;reflexivity|rewrite ScanCursorLamExpr.refines;reflexivity|rewrite ScanCursorForallExpr.refines;reflexivity|rewrite ScanCursorLetExpr.refines;reflexivity|rewrite ScanCursorConstExpr.refines;reflexivity|rewrite ScanCursorProjExpr.refines;reflexivity|rewrite ScanCursorAxiomDecl.refines;reflexivity|rewrite ScanCursorDefDecl.refines;reflexivity|rewrite ScanCursorThmDecl.refines;reflexivity|rewrite ScanCursorOpaqueDecl.refines;reflexivity|rewrite ScanCursorQuotDecl.refines;reflexivity|rewrite ScanCursorIndDecl.refines;reflexivity|rewrite ScanCursorQuotedNat.refines;reflexivity|rewrite ScanFastString.refines;reflexivity].
Qed.
Definition levelPairWord(width:nat)(imax:bool)(b:Bytes)(i:nat):Result LinePayload:=
 match ScanCursorNatListWord.scanNatList width b i with
 |Failure tag position=>Failure tag position
 |Success [a;d] next=>Success(LPLevel(if imax then LRIMax a d else LRMax a d))next
 |Success _ _=>Failure expectedList i end.
Theorem levelPairWord_refines:forall width imax b i,List.length b<width->
 levelPairWord width imax b i=levelPair imax b i.
Proof. intros;unfold levelPairWord,levelPair;rewrite ScanCursorNatListWord.located_refines by assumption;reflexivity. Qed.
Definition readersWord(width:nat)(key:Key):option(Bytes->nat->Result LinePayload):=match key with
 |kBvar=>Some(fun b i=>ScanCursorObject.mapResult(fun n=>LPExpr (ERBvar n))(ScanCursorObjectReaders.natural b i))
 |kSort=>Some(fun b i=>ScanCursorObject.mapResult(fun n=>LPExpr (ERSort n))(ScanCursorObjectReaders.natural b i))
 |kSucc=>Some(fun b i=>ScanCursorObject.mapResult(fun n=>LPLevel (LRSucc n))(ScanCursorObjectReaders.natural b i))
 |kParam=>Some(fun b i=>ScanCursorObject.mapResult(fun n=>LPLevel (LRParam n))(ScanCursorObjectReaders.natural b i))
 |kStr=>Some(fun b i=>ScanCursorObject.mapResult(fun r=>LPName r)(ScanCursorStrNameWord.scanStrName width b i))
 |kNum=>Some(fun b i=>ScanCursorObject.mapResult(fun r=>LPName r)(ScanCursorNumNameWord.scanNumName width b i))
 |kApp=>Some(fun b i=>ScanCursorObject.mapResult(fun r=>LPExpr r)(ScanCursorAppExprWord.scanAppExpr width b i))
 |kLam=>Some(fun b i=>ScanCursorObject.mapResult(fun r=>LPExpr r)(ScanCursorLamExprWord.scanLamExpr width b i))
 |kForallE=>Some(fun b i=>ScanCursorObject.mapResult(fun r=>LPExpr r)(ScanCursorForallExprWord.scanForallExpr width b i))
 |kLetE=>Some(fun b i=>ScanCursorObject.mapResult(fun r=>LPExpr r)(ScanCursorLetExprWord.scanLetExpr width b i))
 |kConst=>Some(fun b i=>ScanCursorObject.mapResult(fun r=>LPExpr r)(ScanCursorConstExprWord.scanConstExpr width b i))
 |kProj=>Some(fun b i=>ScanCursorObject.mapResult(fun r=>LPExpr r)(ScanCursorProjExprWord.scanProjExpr width b i))
 |kNatVal=>Some(fun b i=>ScanCursorObject.mapResult(fun n=>LPExpr (ERNatVal n))(ScanCursorQuotedNat.scanQuotedNatWord width b i))
 |kStrVal=>Some(fun b i=>ScanCursorObject.mapResult(fun value=>LPExpr (ERStrVal value))(ScanFastStringWord.scanString width b i))
 |kAxiom=>Some(fun b i=>ScanCursorObject.mapResult(fun d=>LPDecl d)(ScanCursorAxiomDeclWord.scanAxiomDecl width b i))
 |kDef=>Some(fun b i=>ScanCursorObject.mapResult(fun d=>LPDecl d)(ScanCursorDefDeclWord.scanDefDecl width b i))
 |kThm=>Some(fun b i=>ScanCursorObject.mapResult(fun d=>LPDecl d)(ScanCursorThmDeclWord.scanThmDecl width b i))
 |kOpaque=>Some(fun b i=>ScanCursorObject.mapResult(fun d=>LPDecl d)(ScanCursorOpaqueDeclWord.scanOpaqueDecl width b i))
 |kQuot=>Some(fun b i=>ScanCursorObject.mapResult(fun d=>LPDecl d)(ScanCursorQuotDeclWord.scanQuotDecl width b i))
 |kInductive=>Some(fun b i=>ScanCursorObject.mapResult(fun d=>LPDecl d)(ScanCursorIndDeclWord.scanIndDecl width b i))
 |kMax=>Some(levelPairWord width false)|kImax=>Some(levelPairWord width true)
 |kMeta=>Some(ScanCursorHeader.scanHeaderWord width)|_=>None end.
Theorem word_refines:forall width key,match readersWord width key,readers key with
 |Some current,Some plain=>forall b i,List.length b<width->current b i=plain b i
 |None,None=>True|_,_=>False end.
Proof.
 intros width key;destruct key;cbn[readersWord readers];try exact I;intros b i size;try reflexivity.
 all: first[apply levelPairWord_refines;assumption|apply ScanCursorHeader.word_refines;assumption|
 rewrite ScanCursorStrNameWord.located_refines by assumption;reflexivity|rewrite ScanCursorNumNameWord.located_refines by assumption;reflexivity|rewrite ScanCursorAppExprWord.located_refines by assumption;reflexivity|rewrite ScanCursorLamExprWord.located_refines by assumption;reflexivity|rewrite ScanCursorForallExprWord.located_refines by assumption;reflexivity|rewrite ScanCursorLetExprWord.located_refines by assumption;reflexivity|rewrite ScanCursorConstExprWord.located_refines by assumption;reflexivity|rewrite ScanCursorProjExprWord.located_refines by assumption;reflexivity|rewrite ScanCursorAxiomDeclWord.located_refines by assumption;reflexivity|rewrite ScanCursorDefDeclWord.located_refines by assumption;reflexivity|rewrite ScanCursorThmDeclWord.located_refines by assumption;reflexivity|rewrite ScanCursorOpaqueDeclWord.located_refines by assumption;reflexivity|rewrite ScanCursorQuotDeclWord.located_refines by assumption;reflexivity|rewrite ScanCursorIndDeclWord.located_refines by assumption;reflexivity|rewrite ScanCursorQuotedNat.word_refines by assumption;reflexivity|rewrite ScanFastStringWord.refines by assumption;reflexivity].
Qed.
End ScanCursorPayload.
Print Assumptions ScanCursorPayload.refines.
Print Assumptions ScanCursorPayload.word_refines.
