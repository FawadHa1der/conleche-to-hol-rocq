(** The existing physical memo frame preserves arbitrary nonempty maps,
    provided represented values survive the framed memory change. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaProtectedMemos.
Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaProtectedMemos.
Unset Implicit Arguments.
Module AguaLArenaMemoFrameRelation.
Theorem memo_frame_relation K V schema codec VR m final f : MemoFrame schema m final ->
  (forall w v,VR m w v -> VR final w v) ->
  MemoRelation K V schema codec VR m f -> MemoRelation K V schema codec VR final f.
Proof.
  intros Frame Values [Room [Stamp [Region [At [Unique Reach]]]]].
  destruct (memo_frame_header schema m final Frame) as [StampEq [Base [Count Slots]]].
  unfold MemoRelation;split;[rewrite (proj2 (proj2 Frame));exact Room|].
  split;[rewrite StampEq;exact Stamp|split;[apply memo_frame_region with (m:=m);assumption|]].
  unfold MemoAt;rewrite StampEq,Base,Count;split.
  - intros j Inside Live Allowed;destruct (memo_frame_entries schema m final Frame j) as [S [K1 [K2 Value]]].
    rewrite S in Live;rewrite K1 in Allowed;rewrite K1,K2,Value.
    destruct (At j Inside Live Allowed) as [Valid [v [Found Reading]]];split;[exact Valid|].
    exists v;split;[exact Found|apply Values;exact Reading].
  - split.
    + intros j j' Inside Inside' Live Live' Allowed Same1 Same2.
      destruct (memo_frame_entries schema m final Frame j) as [S [K1 [K2 Value]]].
      destruct (memo_frame_entries schema m final Frame j') as [S' [K1' [K2' Value']]].
      rewrite S in Live;rewrite S' in Live';rewrite K1 in Allowed;rewrite K1,K1' in Same1;rewrite K2,K2' in Same2.
      exact (Unique j j' Inside Inside' Live Live' Allowed Same1 Same2).
    + intros x v Found;destruct (Reach x v Found) as [Decode [Allowed [distance [Live [K1 [K2 Path]]]]]].
      split;[exact Decode|split;[exact Allowed|exists distance]].
      destruct (memo_frame_entries schema m final Frame (memoRun (memoBase schema m) (memoCount schema m)
        (fst (encodeKey K codec x)) (snd (encodeKey K codec x)) distance)) as [S [Key1 [Key2 Value]]].
      rewrite S,Key1,Key2;split;[exact Live|split;[exact K1|split;[exact K2|]]].
      intros earlier Before;rewrite (proj1 (memo_frame_entries schema m final Frame
        (memoRun (memoBase schema m) (memoCount schema m) (fst (encodeKey K codec x)) (snd (encodeKey K codec x)) earlier))).
      exact (Path earlier Before).
Qed.
Print Assumptions memo_frame_relation.
End AguaLArenaMemoFrameRelation.
