(** Full lookup relation for the pinned memo library, including stamps,
    tombstones, collision uniqueness, probe reachability and region bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaMemoLayout.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaMemoLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoRelation.
Definition tombstone := W 18446744073709551615.
Record memoCodec (K:Type) := MemoCodec {
  decodeKey:word->word->K; encodeKey:K->word*word; validKey:word->word->Prop;
  codec_roundtrip:forall a b,validKey a b -> encodeKey (decodeKey a b)=(a,b);
  codec_not_tombstone:forall a b,validKey a b -> a<>tombstone
}.
Definition MemoValue V (VR:mem->word->V->Prop) m w (v:option V) :=
  exists x,v=Some x /\ VR m w x.
Definition MemoAt K V s (codec:memoCodec K) (VR:mem->word->V->Prop) stamp base count m (f:K->option V) :=
  (forall j,InRegion base count j -> memoSlotStamp s m j=stamp -> memoKey1 s m j<>tombstone ->
    validKey K codec (memoKey1 s m j) (memoKey2 s m j) /\
    MemoValue V VR m (memoValue s m j) (f (decodeKey K codec (memoKey1 s m j) (memoKey2 s m j)))) /\
  (forall j j',InRegion base count j -> InRegion base count j' ->
    memoSlotStamp s m j=stamp -> memoSlotStamp s m j'=stamp -> memoKey1 s m j<>tombstone ->
    memoKey1 s m j=memoKey1 s m j' -> memoKey2 s m j=memoKey2 s m j' -> j=j') /\
  forall x v,f x=Some v ->
    decodeKey K codec (fst (encodeKey K codec x)) (snd (encodeKey K codec x))=x /\
    fst (encodeKey K codec x)<>tombstone /\ exists d,
    memoSlotStamp s m (memoRun base count (fst (encodeKey K codec x)) (snd (encodeKey K codec x)) d)=stamp /\
    memoKey1 s m (memoRun base count (fst (encodeKey K codec x)) (snd (encodeKey K codec x)) d)=fst (encodeKey K codec x) /\
    memoKey2 s m (memoRun base count (fst (encodeKey K codec x)) (snd (encodeKey K codec x)) d)=snd (encodeKey K codec x) /\
    forall e,(e<d)%nat -> memoSlotStamp s m
      (memoRun base count (fst (encodeKey K codec x)) (snd (encodeKey K codec x)) e)=stamp.
Definition MemoRegionOK s m :=
  (U (memoCount s m)=0 \/ (1<=U (memoBase s m) /\ U (memoBase s m)+U (memoCount s m)<=memoSlots s m)) /\
  (forall j,U j<memoSlots s m -> U (memoSlotStamp s m j)<=U (memoStamp s m)) /\
  (forall j,U (memoBase s m)+U (memoCount s m)<=U j -> U j<memoSlots s m -> memoSlotStamp s m j<>memoStamp s m) /\
  U (readWord m (tier0 (memoArray s)) (W 0))<=U (memoStamp s m).
Definition MemoRelation K V s codec VR m f :=
  U (memoControl s)+2<=Z.of_nat (List.length (words m (tier0 1))) /\
  memoStamp s m<>W 0 /\ MemoRegionOK s m /\
  MemoAt K V s codec VR (memoStamp s m) (memoBase s m) (memoCount s m) m f.
Lemma zero_not_one : W 0<>W 1.
Proof. intro E; apply (f_equal U) in E; rewrite zero_unsigned,one_unsigned in E; discriminate. Qed.
Theorem memo_region_zero s m : (forall x,readWord m (tier0 1) x=W 0) ->
  (forall x,readWord m (tier0 (memoArray s)) x=W 0) -> MemoRegionOK s m.
Proof.
  intros Ctl Arr; destruct (memo_zero_header s m Ctl Arr) as [Stamp [Base Count]].
  unfold MemoRegionOK; rewrite Stamp,Base,Count; unfold memoSlotStamp; rewrite one_unsigned,Arr,zero_unsigned.
  split.
  - destruct (default_count_bounds (len64 m (tier0 (memoArray s)))) as [Zero|[Bounds Cap]].
    + left; exact Zero.
    + right; split; [lia|exact Bounds].
  - split; [intros; rewrite Arr,zero_unsigned; lia|split; [intros; rewrite Arr; exact zero_not_one|lia]].
Qed.
Theorem memo_relation_zero K V s codec VR m :
  U (memoControl s)+2<=Z.of_nat (List.length (words m (tier0 1))) ->
  (forall x,readWord m (tier0 1) x=W 0) ->
  (forall x,readWord m (tier0 (memoArray s)) x=W 0) ->
  MemoRelation K V s codec VR m (fun _=>None).
Proof.
  intros Room Ctl Arr; unfold MemoRelation; split; [exact Room|].
  destruct (memo_zero_header s m Ctl Arr) as [Stamp [Base Count]].
  split; [rewrite Stamp; intro E; exact (zero_not_one (eq_sym E))|].
  split; [apply memo_region_zero; assumption|].
  unfold MemoAt; rewrite Stamp; unfold memoSlotStamp.
  split; [intros j Region Eq; rewrite Arr in Eq; contradiction (zero_not_one Eq)|].
  split; [intros j j' R R' Eq; rewrite Arr in Eq; contradiction (zero_not_one Eq)|discriminate].
Qed.
Print Assumptions memo_relation_zero.
End AguaLArenaMemoRelation.
