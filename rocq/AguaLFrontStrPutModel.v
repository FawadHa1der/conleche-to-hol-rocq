(** Word-exact result of the complete optimized string writer.  The
    enclosing execution theorem is a successful-run refinement; termination
    and full error correspondence are separate obligations. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLFrontEscapeCursor.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLFrontEscapeCursor.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrPutModel.
Definition strPutEscapeModel fuel classes m start ending :=
  let top:=poolTop m in
  match escapeLoopModel fuel m classes top (poolTier top) (poolIndex top) ending start (W 0) with
  | Some(count,after)=>Some([top;count],set64 after (tier0 1) (W 0) (add top count))
  | None=>None end.
End AguaLFrontStrPutModel.
