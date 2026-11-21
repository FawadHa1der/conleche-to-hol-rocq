(** Ordinary declaration payloads in the complete source line parser come
    from the matching real declaration reader, with its full record. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import ScanTypes Scan ScanCursorResult ScanCursorObject ScanCursorPayload
 ScanCursorNatList ScanCursorHeader ScanCursorIndDecl AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclRoutingPayload.
Import ListNotations ScanTypes ScanCursorResult ScanCursorObject
 AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclRoutingPayload.
Unset Implicit Arguments.
Module AguaLFrontSourceDeclLineReader.
Definition OrdinaryDeclaration record:Prop:=match record with
 |DRAx _ _|DRDef _ _ _ _|DRThm _ _|DROpaque _ _ _|DRQuot _ _=>True|_=>False end.
Theorem ordinary_line_reader key parse b i payload record ending:
 ScanCursorPayload.readers key=Some parse->parse b i=Success payload ending->
 (payload=LPAbsent\/payload=LPDecl record)->OrdinaryDeclaration record->
 exists kind,key=ordinaryKey kind/\payload=LPDecl record/\ordinaryReader kind b i=Success record ending.
Proof.
 destruct key;cbn[ScanCursorPayload.readers];intros Selected Read Shape Ordinary;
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
  rewrite ScanCursorIndDecl.generic in Parsed;
  match type of Parsed with context[scanObject ?fields ?required ?initial ?input ?start]=>
   destruct(scanObject fields required initial input start)as[source endpoint0|tag bad]end;
  cbn[mapResult]in Parsed;try discriminate;
  injection Parsed as Record End;subst record;destruct source as[[ctors recs]types];exfalso;exact Ordinary].
 all:
 first[exists OrdinaryAxiom;split;[reflexivity|split;[reflexivity|exact Parsed]]
 |exists OrdinaryDefinition;split;[reflexivity|split;[reflexivity|exact Parsed]]
 |exists OrdinaryTheorem;split;[reflexivity|split;[reflexivity|exact Parsed]]
 |exists OrdinaryOpaque;split;[reflexivity|split;[reflexivity|exact Parsed]]
 |exists OrdinaryQuotient;split;[reflexivity|split;[reflexivity|exact Parsed]]].
Qed.
End AguaLFrontSourceDeclLineReader.
Print Assumptions AguaLFrontSourceDeclLineReader.ordinary_line_reader.
