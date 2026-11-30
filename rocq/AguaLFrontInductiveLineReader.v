(** Inductive declaration payloads in the complete source line parser come
    from the matching real declaration reader, with its full record. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import ScanTypes Scan ScanCursorResult ScanCursorObject ScanCursorPayload
 ScanCursorAxiomDecl ScanCursorDefDecl ScanCursorThmDecl ScanCursorOpaqueDecl ScanCursorQuotDecl ScanCursorNatList ScanCursorHeader ScanCursorIndDecl AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclRoutingPayload.
Import ListNotations ScanTypes ScanCursorResult ScanCursorObject
 AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclRoutingPayload.
Unset Implicit Arguments.
Module AguaLFrontInductiveLineReader.
Theorem inductive_line_reader key parse b i payload types ctors recs ending:
 ScanCursorPayload.readers key=Some parse->parse b i=Success payload ending->
 (payload=LPAbsent\/payload=LPDecl(DRInd types ctors recs))->
 key=kInductive/\payload=LPDecl(DRInd types ctors recs)/\
 ScanCursorIndDecl.scanIndDecl b i=Success(DRInd types ctors recs)ending.
Proof.
 destruct key;cbn[ScanCursorPayload.readers];intros Selected Read Shape;
 try discriminate;injection Selected as Selected;subst parse.
 all:try solve[
  unfold ScanCursorPayload.levelPair in Read;
  destruct(ScanCursorNatList.scanNatList b i)as[values endpoint|tag bad];[|discriminate];
  destruct values as[|a[|d[|extra tail]]];try discriminate;
  injection Read as Payload End;subst payload ending;destruct Shape;discriminate].
 all:try solve[
  unfold ScanCursorHeader.scanHeader in Read;
  repeat match type of Read with context[if ?test then _ else _]=>destruct test end;try discriminate;
  injection Read as Payload End;subst payload ending;destruct Shape;discriminate].
 all:match type of Read with
 |context[mapResult ?f ?source]=>destruct source as[value endpoint|tag bad]eqn:Parsed;
  cbn[mapResult]in Read;[|discriminate];injection Read as Payload End;subst payload ending;
  destruct Shape as[Impossible|Same];[discriminate|try discriminate]
 end.
 all:injection Same as Record;subst value.
 all:try solve[
  first[rewrite ScanCursorAxiomDecl.generic in Parsed|rewrite ScanCursorDefDecl.generic in Parsed|
   rewrite ScanCursorThmDecl.generic in Parsed|rewrite ScanCursorOpaqueDecl.generic in Parsed|rewrite ScanCursorQuotDecl.generic in Parsed];
  match type of Parsed with context[scanObject ?fields ?required ?initial ?input ?start]=>
   destruct(scanObject fields required initial input start)as[source endpoint0|tag bad]end;
  cbn[mapResult]in Parsed;discriminate].
 repeat split;reflexivity||exact Parsed.
Qed.
End AguaLFrontInductiveLineReader.
Print Assumptions AguaLFrontInductiveLineReader.inductive_line_reader.
