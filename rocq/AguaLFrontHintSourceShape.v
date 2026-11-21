(** Facts forced by successful source hints parsing. They distinguish the
    exact two literal spellings from the regular numeric object. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Arith.Compare_dec Bool.Bool micromega.Lia.
From ConLeche Require Import Scan ScanTypes ScanCursor ScanCursorResult ScanCursorLiteral ScanCursorHints
 ScanCursorKey ScanFastKey ScanCursorValue ScanCursorNumber ScanCursorWord ScanCursorObjectReaders.
Import ListNotations ScanTypes ScanCursorResult.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontHintSourceShape.
Lemma literal_head b i first rest:
 ScanCursorLiteral.matchLit b i(first::rest)0=true->i<List.length b/\ScanCursor.byteAt b i=first.
Proof.
 unfold ScanCursorLiteral.matchLit;cbn[List.length Nat.sub ScanCursorLiteral.matchFuel ScanCursor.byteAt nth].
 destruct(i<?List.length b)eqn:Inside;[|discriminate].
 intro Match;apply andb_true_iff in Match;destruct Match as[Head Tail];apply Nat.ltb_lt in Inside;apply Nat.eqb_eq in Head;auto.
Qed.
Definition HintSourceShape b i hints:=match hints with
 |HRAbbrev=>ScanCursor.byteAt b i=34/\ScanCursor.byteAt b(i+1)=97/\i+1<List.length b
 |HROpaque=>ScanCursor.byteAt b i=34/\ScanCursor.byteAt b(i+1)=111/\i+1<List.length b
 |HRRegular n=>let p:=ScanCursor.skipWs b(i+1)in let ke:=ScanCursorKey.keyEnd b(p+1)in
   let v:=ScanCursorValue.valueAt b p ke in let e:=ScanCursorNumber.numEnd b v in
   ScanCursor.byteAt b i=123/\ke<>0/\v<>p/\ScanCursorObjectReaders.natural b v=Success n e end.
Theorem hints_source_shape b i hints ending:
 ScanCursorHints.scanHints b i=Success hints ending->HintSourceShape b i hints.
Proof.
 unfold ScanCursorHints.scanHints;destruct(ScanCursor.byteAt b i=?34)eqn:Quote.
 - apply Nat.eqb_eq in Quote.
   destruct(ScanCursorLiteral.matchLit b(i+1)(bytes "abbrev""")0)eqn:Abbrev.
   + intro Read;injection Read as Hint End;subst hints ending.
     destruct(literal_head b(i+1)97[98;98;114;101;118;34]Abbrev)as[Inside Head].
     repeat split;assumption.
   + destruct(ScanCursorLiteral.matchLit b(i+1)(bytes "opaque""")0)eqn:Opaque;[|discriminate].
     intro Read;injection Read as Hint End;subst hints ending.
     destruct(literal_head b(i+1)111[112;97;113;117;101;34]Opaque)as[Inside Head].
     repeat split;assumption.
 - destruct(ScanCursor.byteAt b i=?123)eqn:Brace;[|discriminate];apply Nat.eqb_eq in Brace.
   set(p:=ScanCursor.skipWs b(i+1));destruct(negb(ScanCursor.byteAt b p=?34));[discriminate|].
   set(ke:=ScanCursorKey.keyEnd b(p+1));destruct(ke=?0)eqn:Key;[discriminate|];apply Nat.eqb_neq in Key.
   destruct(ScanFastKey.keyAt b p(ke-(p+1)));try discriminate.
   set(v:=ScanCursorValue.valueAt b p ke);destruct(v=?p)eqn:Value;[discriminate|];apply Nat.eqb_neq in Value.
   set(e:=ScanCursorNumber.numEnd b v);destruct(e=?v)eqn:Number;[discriminate|].
   destruct(ScanCursor.byteAt b(ScanCursor.skipWs b e)=?125);[|discriminate].
   intro Read;injection Read as Hint End;subst hints ending.
   unfold HintSourceShape;fold p ke v e;repeat split;try assumption.
   unfold ScanCursorObjectReaders.natural;fold e;rewrite Number;reflexivity.
Qed.
Lemma hints_source_inside b i hints ending:
 ScanCursorHints.scanHints b i=Success hints ending->i<List.length b.
Proof.
 intro Read;destruct(lt_dec i(List.length b));[assumption|].
 assert(Byte:ScanCursor.byteAt b i=0)by(unfold ScanCursor.byteAt;rewrite nth_overflow by lia;reflexivity).
 unfold ScanCursorHints.scanHints in Read;rewrite Byte in Read;discriminate.
Qed.
End AguaLFrontHintSourceShape.
Print Assumptions AguaLFrontHintSourceShape.hints_source_shape.
