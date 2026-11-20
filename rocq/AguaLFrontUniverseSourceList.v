(** The strict source list parser and the original permissive ls_put scan
    collect identical IDs whenever the source parse and physical scan succeed.
    Every numeric payload is derived, including rejection of long IDs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLFrontInputList AguaLFrontIdLookup AguaLFrontNatIds
 AguaLFrontReadNatValue AguaLFrontUniverseReadModel AguaLFrontUniverseReadIds AguaLFrontUniverseSourceStep
 Scan ScanCursor ScanCursorNumber ScanCursorWord ScanCursorNatList ScanCursorResult.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLFrontInputList AguaLFrontIdLookup AguaLFrontNatIds
 AguaLFrontReadNatValue AguaLFrontUniverseReadModel AguaLFrontUniverseReadIds AguaLFrontUniverseSourceStep ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniverseSourceList.
Lemma universe_ws_class c:Scan.isWs c=true->Nat.eqb c 93=false /\Scan.isDigit c=false.
Proof.
 unfold Scan.isWs;rewrite !orb_true_iff;intros[[E|E]|E];apply Nat.eqb_eq in E;subst c;split;reflexivity.
Qed.
Local Opaque U W readNatValue frontIdLookup.
Theorem universe_source_loop parserFuel m:
 Z.of_nat(List.length(bytes m 243))<wordModulus->forall readFuel i acc want ids ending entries,
 ScanCursorNatList.loopFuel parserFuel(frontInput m)i acc want=Success ids ending->
 universeReadFuel readFuel m(W(Z.of_nat i))=Some entries->
 ids=rev acc++map universeEntryId entries.
Proof.
 intro Size;induction parserFuel as[|parserFuel IH];intros readFuel i acc want ids ending entries Parsed Run;[discriminate|].
 destruct readFuel as[|readFuel];[discriminate|].
 cbn[ScanCursorNatList.loopFuel]in Parsed.
 destruct(Nat.ltb i(List.length(frontInput m)))eqn:Inside;[|discriminate];apply Nat.ltb_lt in Inside.
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 assert(Index:Z.of_nat i<wordModulus)by lia.
 assert(NotEnd:Nat.leb(List.length(frontInput m))i=false)by(apply Nat.leb_gt;lia).
 cbn[universeReadFuel]in Run;rewrite(universe_read_next_source m i Size Index)in Run.
 unfold universeNaturalNext in Run;rewrite NotEnd in Run.
 set(c:=ScanCursor.byteAt(frontInput m)i)in *.
 destruct(Scan.isWs c)eqn:Whitespace.
 - destruct(universe_ws_class c Whitespace)as[Close Digit];rewrite Close,Digit in Run.
   eapply IH;[exact Parsed|exact Run].
 - destruct(Nat.eqb c 93)eqn:Close.
   + destruct(want&&negb(Nat.eqb(List.length acc)0));[discriminate|].
     injection Parsed as Ids End;injection Run as Entries;subst ids entries;rewrite app_nil_r;reflexivity.
   + destruct(Nat.eqb c 44)eqn:Comma.
     * apply Nat.eqb_eq in Comma;rewrite Comma in Run;change(Scan.isDigit 44)with false in Run.
       destruct want;[discriminate|];eapply IH;[exact Parsed|exact Run].
     * destruct(Scan.isDigit c)eqn:Digit;[|discriminate].
       destruct want;[|discriminate];cbn[negb]in Parsed.
       set(e:=ScanCursorNumber.numEnd(frontInput m)i)in *.
       destruct(Nat.eqb e i)eqn:Empty;[discriminate|].
       destruct(Nat.ltb i e)eqn:Progress;[|discriminate];apply Nat.ltb_lt in Progress.
       rewrite(proj2(Nat.leb_gt e i)Progress)in Run.
       set(id:=readNatValue m(W(Z.of_nat i))(W(Z.of_nat e)))in *.
       destruct(eqb id(W 18446744073709551615))eqn:Sentinel;[discriminate|].
       destruct(frontIdLookup 65(W 71)(MemoSchema 73(W 66))m id)as[value|]eqn:Found;[|discriminate].
       destruct(universeReadFuel readFuel m(W(Z.of_nat e)))as[rest|]eqn:Rest;[|discriminate].
       injection Run as Entries;subst entries.
       pose proof(IH readFuel e(ScanCursorWord.readNatAt(frontInput m)i e::acc)false ids ending rest Parsed Rest)as Same.
       cbn[rev]in Same;rewrite <-app_assoc in Same;cbn[app]in Same.
       change(ids=rev acc++wordId id::map universeEntryId rest).
       change id with(readNatValue m(W(Z.of_nat i))(W(Z.of_nat e))).
       rewrite(universe_read_number_value m i e Size eq_refl Progress(proj1(eqb_false _ _)Sentinel));exact Same.
Qed.
Theorem universe_source_list parserFuel readFuel m start ids ending entries:
 Z.of_nat(List.length(bytes m 243))<wordModulus->
 ScanCursorNatList.loopFuel parserFuel(frontInput m)(Datatypes.S start)[]true=Success ids ending->
 universeReadFuel readFuel m(W(Z.of_nat(Datatypes.S start)))=Some entries->map universeEntryId entries=ids.
Proof. intros Size Parsed Run;symmetry;exact(universe_source_loop parserFuel m Size readFuel(Datatypes.S start)[]true ids ending entries Parsed Run). Qed.
End AguaLFrontUniverseSourceList.
Print Assumptions AguaLFrontUniverseSourceList.universe_source_list.
