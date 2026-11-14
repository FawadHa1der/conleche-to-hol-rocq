(** The actual source mapIdx changes chunk keys into contiguous rank keys. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeys ExportRoundsKeysFind ExportRoundsSegment ExportRoundsSegmentHeld ExportRoundsRankStarts.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsByRank.
Fixpoint indexed A B(f:nat->A->B)i xs:=match xs with
 |[]=>[]|x::xs=>f i x::indexed A B f(S i)xs end.
Lemma indexed_length A B(f:nat->A->B)xs:forall i,length(indexed A B f i xs)=length xs.
Proof. induction xs;intro i;cbn[indexed length];auto. Qed.
Lemma indexed_nth A B(f:nat->A->B)xs:forall i k,nth_error(indexed A B f i xs)k=
 option_map(f(i+k))(nth_error xs k).
Proof.
 induction xs as[|x xs IH];intros i[|k];cbn[indexed nth_error option_map];try reflexivity.
 - rewrite Nat.add_0_r;reflexivity.
 - rewrite IH;replace(S i+k)with(i+S k)by lia;reflexivity.
Qed.
Definition byRank A(s:ExportRoundsSegment.Seg A)base:=
 let st:=ExportRoundsRankStarts.starts(ExportRoundsSegment.keys s)base in
 ExportRoundsSegment.mkSeg A(ExportRoundsSegment.tabs s)
 (indexed _ _ (fun c key=>ExportRoundsKeys.mkKeys(nth c st 0)(ExportRoundsKeys.count key)[])0(ExportRoundsSegment.keys s))st.
Definition rEnd A(s:ExportRoundsSegment.Seg A)base:=
 nth(length(ExportRoundsSegment.keys s))(ExportRoundsRankStarts.starts(ExportRoundsSegment.keys s)base)0.
Theorem ending A(s:ExportRoundsSegment.Seg A)base:
 rEnd A s base=ExportRoundsRankStarts.spec(ExportRoundsSegment.keys s)base(length(ExportRoundsSegment.keys s)).
Proof. apply(proj2(ExportRoundsRankStarts.correct(ExportRoundsSegment.keys s)base));lia. Qed.
Theorem ordered A(s:ExportRoundsSegment.Seg A)base:ExportRoundsKeysFind.Ordered(ExportRoundsSegment.starts(byRank A s base)).
Proof. apply ExportRoundsRankStarts.ordered. Qed.
Lemma key_at A(s:ExportRoundsSegment.Seg A)base c key:c<length(ExportRoundsSegment.keys s)->nth_error(ExportRoundsSegment.keys s)c=Some key->
 nth_error(ExportRoundsSegment.keys(byRank A s base))c=
 Some(ExportRoundsKeys.mkKeys(ExportRoundsRankStarts.spec(ExportRoundsSegment.keys s)base c)(ExportRoundsKeys.count key)[]).
Proof.
 intros Bound Key;unfold byRank;cbn[ExportRoundsSegment.keys];rewrite indexed_nth,Key;cbn[option_map].
 rewrite(proj2(ExportRoundsRankStarts.correct(ExportRoundsSegment.keys s)base))by lia;reflexivity.
Qed.
Theorem get_slot A(s:ExportRoundsSegment.Seg A)base c key k:
 length(ExportRoundsSegment.tabs s)=length(ExportRoundsSegment.keys s)->
 c<length(ExportRoundsSegment.keys s)->nth_error(ExportRoundsSegment.keys s)c=Some key->k<ExportRoundsKeys.count key->
 ExportRoundsSegment.get A(byRank A s base)(ExportRoundsRankStarts.spec(ExportRoundsSegment.keys s)base c+k)=
 ExportRoundsSegment.getAt A s c k.
Proof.
 intros Length Bound Key K;pose proof(ExportRoundsRankStarts.correct(ExportRoundsSegment.keys s)base)as[StLength St].
 assert(KeyNth:nth c(ExportRoundsSegment.keys s)ExportRoundsKeys.default=key)by(apply nth_error_nth;exact Key).
 assert(Holds:ExportRoundsSegment.holds A(byRank A s base)c(ExportRoundsRankStarts.spec(ExportRoundsSegment.keys s)base c+k)=true).
 {unfold ExportRoundsSegment.holds;cbn[byRank ExportRoundsSegment.starts];rewrite !St by lia.
  cbn[ExportRoundsRankStarts.spec];rewrite KeyNth;apply Bool.andb_true_iff;split;[apply Nat.leb_le|apply Nat.ltb_lt];lia. }
 rewrite ExportRoundsSegmentHeld.get_holds with(c:=c);[|apply ordered|cbn[byRank ExportRoundsSegment.tabs ExportRoundsSegment.starts];lia|cbn[byRank ExportRoundsSegment.tabs];lia|exact Holds].
 unfold ExportRoundsSegment.atC;rewrite(key_at A s base c key Bound Key).
 unfold ExportRoundsKeys.idx;cbn[ExportRoundsKeys.ids ExportRoundsKeys.first ExportRoundsKeys.count].
 assert(Low:(ExportRoundsRankStarts.spec(ExportRoundsSegment.keys s)base c<=?ExportRoundsRankStarts.spec(ExportRoundsSegment.keys s)base c+k)=true)by(apply Nat.leb_le;lia).
 assert(High:(ExportRoundsRankStarts.spec(ExportRoundsSegment.keys s)base c+k<?ExportRoundsRankStarts.spec(ExportRoundsSegment.keys s)base c+ExportRoundsKeys.count key)=true)by(apply Nat.ltb_lt;lia).
 rewrite Low,High;cbn[andb];replace(ExportRoundsRankStarts.spec(ExportRoundsSegment.keys s)base c+k-ExportRoundsRankStarts.spec(ExportRoundsSegment.keys s)base c)with k by lia.
 reflexivity.
Qed.
End ExportRoundsByRank.
Print Assumptions ExportRoundsByRank.get_slot.
