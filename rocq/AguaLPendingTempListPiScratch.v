(** Watch only the scratch CLevels rows while the physical cursor
    is high. A row is inserted on the actual scratch miss only. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaPoolReadback
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempListPiResult AguaLPendingTempListAfterWrites AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaPoolReadback
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiScratch.
Local Notation P := AguaCheckerSourceProgram.
Local Notation L := (constructorSchema CLevels).
Definition Pick m i o n :=
  U i < U (count L m (W 1)) /\
  field L m (W 1) i (W 0) = o /\ field L m (W 1) i (W 1) = n.
Definition Inserted k m i o n :=
  i = count L m (W 1) /\ U (poolIndex o) + U n <= 1099511627776 /\
  (exists flag, ld64 m (tier0 1) (W 1) = Ok flag /\ flag <> W 0) /\
  exists p h j s vs t, k = Datatypes.S p /\ heap s = m /\
    invoke P (exec P p) "ls_push" [W 1;o;n;h;j] s = Ok (vs,t).
Definition Mark := mem -> word -> word -> word -> Prop.
Definition Valid (M : Mark) m := poolTier (poolTop m) = W 1 ->
  forall i o n, Pick m i o n -> n <> W 0 -> M m i o n.
Definition Geometry (m : mem) (_ : word) o n :=
  1099511627776 <= U o /\ U o + U n <= U (poolTop m).
Definition Payload (m : mem) (_ : word) o n :=
  Forall AguaLPendingTempListPiResult.Direct (poolWords m o n).
Definition Both m i o n := Geometry m i o n /\ Payload m i o n.
Definition Fresh input pins (M : Mark) :=
  forall owner k outputs args s vs t i o n,
    allowed owner "intern_ls" = true ->
    site abiFuelM (loaded input pins) owner (Datatypes.S k) (Call outputs "intern_ls" args) s ->
    evalArgs args s = Ok [o;n] ->
    invoke P (exec P k) "intern_ls" [o;n] s = Ok (vs,t) ->
    Inserted k (heap s) i o n -> poolTier (poolTop (heap s)) = W 1 ->
    n <> W 0 -> M (heap s) i o n.
Definition Covers o n x := U o <= 1099511627776 + U x < U o + U n.
Definition Stores input pins :=
  forall owner k tier j e s u x v i o n,
    AguaLPendingTempListAfterWrites.writers owner = true ->
    AguaLPendingTempListAfterWrites.constant e = false ->
    site abiFuelM (loaded input pins) owner (Datatypes.S k) (St64T 0 tier j e) s ->
    evalE tier s = Ok u -> tierA 0 u = Tiered 0 true ->
    evalE j s = Ok x -> evalE e s = Ok v ->
    bound x (words (heap s) (tierA 0 u)) = true ->
    poolTier (poolTop (heap s)) = W 1 -> Pick (heap s) i o n ->
    Geometry (heap s) i o n -> Payload (heap s) i o n -> Covers o n x ->
    AguaLPendingTempListPiResult.Direct v.
End AguaLPendingTempListPiScratch.
