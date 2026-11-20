(** Physical endpoint bounds for every concrete source line payload reader
    and every continuing field edge. No payload-reader success is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursorResult ScanCursorNumber ScanCursorObject ScanCursorObjectReaders
 ScanCursorNatList ScanCursorHeader ScanCursorPayload ScanCursorLineControl
 AguaLFrontSourceSlotNat AguaLFrontSourceSubEnd AguaLFrontSourceLineField AguaLFrontSourceLineRecordReaders
 AguaLFrontSourceLineLiteralReaders AguaLFrontSourceLineDeclReaders.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceSlotNat AguaLFrontSourceSubEnd
 AguaLFrontSourceLineField AguaLFrontSourceLineRecordReaders AguaLFrontSourceLineLiteralReaders AguaLFrontSourceLineDeclReaders.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineBounds.
Theorem line_payload_bounds b key start parse payload endpoint:
 start<=List.length b->ScanCursorPayload.readers key=Some parse->parse b start=Success payload endpoint->
 start<endpoint<=List.length b.
Proof.
 intros Inside Named Read;destruct key;cbn[ScanCursorPayload.readers]in Named;try discriminate;
 inversion Named;subst parse;clear Named.
 - change(lineRecordParse kApp b start=Success payload endpoint)in Read;exact(proj1(line_record_bounds b kApp start payload endpoint I Read)).
 - change(lineDeclParse kAxiom b start=Success payload endpoint)in Read;exact(proj1(declaration_parse_bounds b kAxiom start payload endpoint ltac:(unfold LineDeclarationKey;intuition congruence)Read)).
 - unfold ScanCursorObjectReaders.natural in Read.
   destruct(ScanCursorNumber.numEnd b start=?start)eqn:Empty;cbn[ScanCursorObject.mapResult]in Read;[discriminate|].
   inversion Read;subst endpoint;apply Nat.eqb_neq in Empty;pose proof(num_end_bounds b start)as[Low High];rewrite Nat.max_r in High by exact Inside;lia.
 - change(lineRecordParse kConst b start=Success payload endpoint)in Read;exact(proj1(line_record_bounds b kConst start payload endpoint I Read)).
 - change(lineDeclParse kDef b start=Success payload endpoint)in Read;exact(proj1(declaration_parse_bounds b kDef start payload endpoint ltac:(unfold LineDeclarationKey;intuition congruence)Read)).
 - change(lineRecordParse kForallE b start=Success payload endpoint)in Read;exact(proj1(line_record_bounds b kForallE start payload endpoint I Read)).
 - unfold ScanCursorPayload.levelPair in Read;destruct(ScanCursorNatList.scanNatList b start)as[values ending|tag error]eqn:List;[|discriminate].
   destruct values as[|a[|d[|extra rest]]];try discriminate;inversion Read;subst endpoint;exact(natural_list_bounds _ _ _ _ List).
 - change(lineDeclParse kInductive b start=Success payload endpoint)in Read;exact(proj1(declaration_parse_bounds b kInductive start payload endpoint ltac:(unfold LineDeclarationKey;intuition congruence)Read)).
 - change(lineRecordParse kLam b start=Success payload endpoint)in Read;exact(proj1(line_record_bounds b kLam start payload endpoint I Read)).
 - change(lineRecordParse kLetE b start=Success payload endpoint)in Read;exact(proj1(line_record_bounds b kLetE start payload endpoint I Read)).
 - unfold ScanCursorPayload.levelPair in Read;destruct(ScanCursorNatList.scanNatList b start)as[values ending|tag error]eqn:List;[|discriminate].
   destruct values as[|a[|d[|extra rest]]];try discriminate;inversion Read;subst endpoint;exact(natural_list_bounds _ _ _ _ List).
 - exact(ScanCursorHeader.success_bounds _ _ _ _ Read).
 - change(lineLiteralParse kNatVal b start=Success payload endpoint)in Read;exact(proj1(literal_parse_bounds b kNatVal start payload endpoint ltac:(unfold LineLiteralKey;intuition congruence)Read)).
 - change(lineRecordParse kNum b start=Success payload endpoint)in Read;exact(proj1(line_record_bounds b kNum start payload endpoint I Read)).
 - change(lineDeclParse kOpaque b start=Success payload endpoint)in Read;exact(proj1(declaration_parse_bounds b kOpaque start payload endpoint ltac:(unfold LineDeclarationKey;intuition congruence)Read)).
 - unfold ScanCursorObjectReaders.natural in Read.
   destruct(ScanCursorNumber.numEnd b start=?start)eqn:Empty;cbn[ScanCursorObject.mapResult]in Read;[discriminate|].
   inversion Read;subst endpoint;apply Nat.eqb_neq in Empty;pose proof(num_end_bounds b start)as[Low High];rewrite Nat.max_r in High by exact Inside;lia.
 - change(lineRecordParse kProj b start=Success payload endpoint)in Read;exact(proj1(line_record_bounds b kProj start payload endpoint I Read)).
 - change(lineDeclParse kQuot b start=Success payload endpoint)in Read;exact(proj1(declaration_parse_bounds b kQuot start payload endpoint ltac:(unfold LineDeclarationKey;intuition congruence)Read)).
 - unfold ScanCursorObjectReaders.natural in Read.
   destruct(ScanCursorNumber.numEnd b start=?start)eqn:Empty;cbn[ScanCursorObject.mapResult]in Read;[discriminate|].
   inversion Read;subst endpoint;apply Nat.eqb_neq in Empty;pose proof(num_end_bounds b start)as[Low High];rewrite Nat.max_r in High by exact Inside;lia.
 - change(lineRecordParse kStr b start=Success payload endpoint)in Read;exact(proj1(line_record_bounds b kStr start payload endpoint I Read)).
 - change(lineLiteralParse kStrVal b start=Success payload endpoint)in Read;exact(proj1(literal_parse_bounds b kStrVal start payload endpoint ltac:(unfold LineLiteralKey;intuition congruence)Read)).
 - unfold ScanCursorObjectReaders.natural in Read.
   destruct(ScanCursorNumber.numEnd b start=?start)eqn:Empty;cbn[ScanCursorObject.mapResult]in Read;[discriminate|].
   inversion Read;subst endpoint;apply Nat.eqb_neq in Empty;pose proof(num_end_bounds b start)as[Low High];rewrite Nat.max_r in High by exact Inside;lia.
 - change(lineDeclParse kThm b start=Success payload endpoint)in Read;exact(proj1(declaration_parse_bounds b kThm start payload endpoint ltac:(unfold LineDeclarationKey;intuition congruence)Read)).
Qed.
Theorem line_field_bounds b position key start kind index pl endpoint nextKind nextIndex payload:
 (position<start<=List.length b)->kind<=3->
 lineSourceField ScanCursorPayload.readers b position key start kind index pl=
 LineSourceMore endpoint nextKind nextIndex payload->
 position<endpoint<=List.length b/\nextKind<=3.
Proof.
 intros Bounds Kind;unfold lineSourceField;destruct(Scan.indexKey key)as[ik|].
 - destruct(negb(kind=?0));[discriminate|].
   destruct(ScanCursorNumber.numEnd b start=?start);[discriminate|].
   destruct(position<?ScanCursorNumber.numEnd b start)eqn:Progress;[|discriminate].
   intro Run;inversion Run;subst;apply Nat.ltb_lt in Progress.
   pose proof(num_end_bounds b start)as[Low High];rewrite Nat.max_r in High by lia;split;[lia|apply ScanCursorLineControl.kind_bound].
 - destruct(ScanCursorPayload.readers key)as[parse|]eqn:Named;[|discriminate].
   destruct(negb(isAbsent pl));[discriminate|].
   destruct(parse b start)as[value ending|tag error]eqn:Read;[|discriminate].
   destruct(position<?ending)eqn:Progress;[|discriminate];intro Run;inversion Run;subst.
   pose proof(line_payload_bounds b key start parse payload endpoint ltac:(lia)Named Read)as End.
   apply Nat.ltb_lt in Progress;split;lia.
Qed.
End AguaLFrontSourceLineBounds.
Print Assumptions AguaLFrontSourceLineBounds.line_field_bounds.
