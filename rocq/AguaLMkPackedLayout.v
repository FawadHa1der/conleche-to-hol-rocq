(** Actual metadata column layout for packed expression wrappers. *)
From ConLeche Require Import AguaLArenaExprPackedUpdate.
Import AguaLArenaExprPackedUpdate.
Module AguaLMkPackedLayout.
Definition packedMetadataColumn k:=match k with PApp=>42|PLam=>43|PForall=>44 end.
End AguaLMkPackedLayout.
