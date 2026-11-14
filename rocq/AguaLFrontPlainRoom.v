(** Successful bulk-copy checks preserve the selected pool tier's room
    invariant and establish the exact unwrapped output count. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaGrowthFrame AguaLFrontPoolAppendFrame AguaLFrontPoolRoom
  AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontEscapeRunChecks AguaLFrontEscapeGrowth.
Import X64Words AguaL AguaLArenaPool AguaLArenaPoolAddress AguaLArenaGrowthFrame
  AguaLFrontPoolAppendFrame AguaLFrontPoolRoom AguaLFrontEscapeRun AguaLFrontEscapeRunFacts
  AguaLFrontEscapeRunChecks AguaLFrontEscapeGrowth.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontPlainRoom.
Local Opaque word byte U W add sub poolTier poolIndex escapeRunMemory escapeScan.
Theorem escape_run_room m classes top ending index count :
  PoolSmall m -> PoolRoom m top count ->
  EscapeRunChecked m classes(poolTier top)(poolIndex top)ending index count ->
  U(add count(sub(escapeScan m classes ending index)index))=
    U count+U(escapeScan m classes ending index)-U index /\
  PoolRoom(escapeRunMemory m classes(poolTier top)(poolIndex top)ending index count)top
    (add count(sub(escapeScan m classes ending index)index)).
Proof.
  intros Small Room [Order[End[Dest Input]]].
  pose proof(pool_room_small m top count Small Room)as Bound.
  pose proof(pool_small_selected m(poolTier top)Small)as Size.
  pose proof(escape_scan_bounds m classes ending index Order)as Scan.
  assert(Base:U(add(poolIndex top)count)=U(poolIndex top)+U count).
  { rewrite add_unsigned,Z.mod_small;pose proof(pool_index_bound top);pose proof(U_range count);unfold wordModulus;lia. }
  unfold blockBound in Dest;apply Z.leb_le in Dest;rewrite Base,escape_run_count in Dest by exact Order.
  assert(Count:U(add count(sub(escapeScan m classes ending index)index))=
    U count+U(escapeScan m classes ending index)-U index).
  { rewrite add_unsigned,escape_run_count by exact Order;rewrite Z.mod_small;
      pose proof(U_range count);pose proof(pool_index_bound top);unfold wordModulus;lia. }
  split;[exact Count|unfold PoolRoom;rewrite Count].
  pose proof(escape_run_growth m classes(poolTier top)(poolIndex top)ending index count)as Frame.
  rewrite(growth_sizes _ _ _ Frame);lia.
Qed.
Print Assumptions escape_run_room.
End AguaLFrontPlainRoom.
