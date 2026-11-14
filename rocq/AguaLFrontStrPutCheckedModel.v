(** Complete string writer model retaining the actual scan/copy bounds
    at every loop iteration.  Successful execution establishes these checks. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLFrontEscapeCheckedModel.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLFrontEscapeCheckedModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrPutCheckedModel.
Definition strPutCheckedModel fuel classes m start ending :=
  let top:=poolTop m in
  match escapeCheckedLoop fuel m classes top (poolTier top) (poolIndex top) ending start (W 0) with
  | Some(count,after)=>Some([top;count],set64 after (tier0 1) (W 0) (add top count))
  | None=>None end.
End AguaLFrontStrPutCheckedModel.
