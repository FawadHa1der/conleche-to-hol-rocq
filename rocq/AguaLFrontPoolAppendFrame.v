(** Both actual string-writer operations preserve the old physical pool
    prefix.  Range checks and the concrete pool-index invariant justify the
    write intervals; the proof also preserves both backing-array capacities. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPoolPrefix AguaLArenaGrowthFrame AguaLFrontPoolPrefixFrame
  AguaLFrontEscapeRun AguaLFrontEscapeRunChecks AguaLFrontEscapeRunRead AguaLFrontEscapeGrowth
  AguaLFrontUtf8Model AguaLFrontUtf8Growth AguaLFrontUtf8ReadResult AguaLFrontUtf8PoolCursor.
Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLArenaGrowthFrame
  AguaLFrontPoolPrefixFrame AguaLFrontEscapeRun AguaLFrontEscapeRunChecks AguaLFrontEscapeRunRead
  AguaLFrontEscapeGrowth AguaLFrontUtf8Model AguaLFrontUtf8Growth AguaLFrontUtf8ReadResult AguaLFrontUtf8PoolCursor.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontPoolAppendFrame.
Local Opaque word byte U W add sub poolTier poolIndex.
Lemma pool_small_selected m tier : PoolSmall m ->
  Z.of_nat(List.length(words m(tierA 0 tier)))<1099511627776.
Proof.
  intros[Low High];unfold tierA;destruct(negb(Z.eqb(Z.land(U tier)1)0));assumption.
Qed.
Lemma pool_small_growth a m final : GrowthFrame a m final -> PoolSmall m -> PoolSmall final.
Proof. intros Frame[Low High];unfold PoolSmall;rewrite !(growth_sizes _ _ _ Frame);split;assumption. Qed.
Theorem escape_run_pool_prefix m classes top ending index count :
  U top<2199023255552 -> PoolSmall m ->
  U(poolIndex top)+U count<1099511627776 ->
  EscapeRunChecked m classes(poolTier top)(poolIndex top)ending index count ->
  PoolPrefixAgree m(escapeRunMemory m classes(poolTier top)(poolIndex top)ending index count)top.
Proof.
  intros Top Small Count Checked;apply pool_prefix_from_tier;[exact Top|apply escape_run_growth|].
  intros x Before;apply escape_run_read_frame;[exact Checked| |].
  - pose proof(pool_small_selected m(poolTier top)Small);unfold wordModulus;lia.
  - left;rewrite add_unsigned,Z.mod_small;pose proof(pool_index_bound top);pose proof(U_range count);unfold wordModulus;lia.
Qed.
Theorem utf8_put_pool_prefix m top count cp advanced final :
  U top<2199023255552 ->
  U(poolIndex top)+U count+Z.of_nat(List.length(utf8Words cp))<1099511627776 ->
  utf8PutModel m top count cp=Some(advanced,final) -> PoolPrefixAgree m final top.
Proof.
  intros Top Capacity Run;apply pool_prefix_from_tier;[exact Top|eapply utf8_put_growth;exact Run|].
  intros x Before;change(readWord final(tierA 0(utf8Tier top))x=readWord m(tierA 0(utf8Tier top))x).
  apply(utf8_put_read_frame m top count cp advanced final x);
    [apply utf8_pool_cursor_fits;exact Capacity|exact Run|].
  left;rewrite(utf8_pool_cursor_offset top count cp Capacity);pose proof(U_range count);lia.
Qed.
Print Assumptions escape_run_pool_prefix.
Print Assumptions utf8_put_pool_prefix.
End AguaLFrontPoolAppendFrame.
