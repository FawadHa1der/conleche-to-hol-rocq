(** Every byte inspected by a selected key branch belongs to the key's
    declared content interval; no blanket lookahead room is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes AguaLFrontKeyOracle.
Import ListNotations ScanTypes AguaLFrontKeyOracle.
Unset Implicit Arguments.
Module AguaLFrontKeyLocality.
Ltac finish_locality read :=
 repeat match goal with |-context[if Nat.eqb ?count ?n then _ else _]=>
  let test:=fresh "test" in destruct(Nat.eqb count n)eqn:test;
  [apply Nat.eqb_eq in test;subst count|] end;
 unfold lit1,lit2,lit3,lit4,lit5,lit6,lit7,lit8,lit9,lit10;
 repeat match goal with H:forall k,k+1 < ?count -> read k=_|-context[read ?k]=>
  rewrite (H k) by lia end;reflexivity.
Lemma local_105 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 105 count=keyOracle other 105 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Lemma local_100 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 100 count=keyOracle other 100 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Lemma local_110 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 110 count=keyOracle other 110 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Lemma local_104 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 104 count=keyOracle other 104 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Lemma local_111 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 111 count=keyOracle other 111 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Lemma local_115 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 115 count=keyOracle other 115 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Lemma local_116 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 116 count=keyOracle other 116 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Lemma local_113 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 113 count=keyOracle other 113 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Lemma local_114 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 114 count=keyOracle other 114 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Lemma local_118 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 118 count=keyOracle other 118 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Lemma local_107 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 107 count=keyOracle other 107 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Lemma local_117 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 117 count=keyOracle other 117 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Lemma local_112 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 112 count=keyOracle other 112 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Lemma local_108 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 108 count=keyOracle other 108 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Lemma local_99 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 99 count=keyOracle other 99 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Lemma local_97 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 97 count=keyOracle other 97 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Lemma local_98 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 98 count=keyOracle other 98 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Lemma local_109 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 109 count=keyOracle other 109 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Lemma local_102 (read other:nat->nat) count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read 102 count=keyOracle other 102 count.
Proof. intro Observe;unfold keyOracle;cbn beta iota zeta;finish_locality read. Qed.
Theorem key_oracle_local read other first count :
 (forall k,k+1<count -> read k=other k) -> keyOracle read first count=keyOracle other first count.
Proof.
 intro Observe;destruct(in_dec Nat.eq_dec first knownHeads)as[Known|Missing].
 - unfold knownHeads in Known;repeat destruct Known as [Known|Known];try contradiction;subst first;
   first [apply local_105;exact Observe|apply local_100;exact Observe|apply local_110;exact Observe|apply local_104;exact Observe|apply local_111;exact Observe|apply local_115;exact Observe|apply local_116;exact Observe|apply local_113;exact Observe|apply local_114;exact Observe|apply local_118;exact Observe|apply local_107;exact Observe|apply local_117;exact Observe|apply local_112;exact Observe|apply local_108;exact Observe|apply local_99;exact Observe|apply local_97;exact Observe|apply local_98;exact Observe|apply local_109;exact Observe|apply local_102;exact Observe].
 - rewrite !unknown by exact Missing;reflexivity.
Qed.
Print Assumptions key_oracle_local.
End AguaLFrontKeyLocality.
