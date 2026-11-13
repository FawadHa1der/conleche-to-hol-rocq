(** Pointwise transport and empty-region construction for the exact memo
    logical relation; neither requires equality of functions. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation.
Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation.
Unset Implicit Arguments.
Module AguaLArenaMemoAtPointwise.
Theorem memo_at_pointwise K V schema codec VR epoch base count m f g :
  (forall key,f key=g key) -> MemoAt K V schema codec VR epoch base count m f ->
  MemoAt K V schema codec VR epoch base count m g.
Proof.
  intros Equal [At [Unique Reach]];split.
  - intros j Inside Live Allowed;destruct (At j Inside Live Allowed) as [Valid [value [Found Reading]]].
    split;[exact Valid|exists value;split;[rewrite <-Equal;exact Found|exact Reading]].
  - split;[exact Unique|intros key value Found;apply (Reach key value);rewrite Equal;exact Found].
Qed.
Theorem memo_at_empty K V schema codec VR epoch base count m f :
  (forall key,f key=None) -> (forall j,InRegion base count j -> memoSlotStamp schema m j<>epoch) ->
  MemoAt K V schema codec VR epoch base count m f.
Proof.
  intros Empty Free;split;[intros j Inside Live;exfalso;exact (Free j Inside Live)|split].
  - intros j j' Inside Inside' Live;exfalso;exact (Free j Inside Live).
  - intros key value Found;rewrite Empty in Found;discriminate.
Qed.
Print Assumptions memo_at_pointwise.
End AguaLArenaMemoAtPointwise.
