(** Successful actual bulk copies append exactly their zero-extended
    input run to the existing output in the physical pool. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolAddress
  AguaLFrontPoolAppendFrame AguaLFrontPoolRoom AguaLFrontPlainRoom AguaLFrontPoolWritten
  AguaLFrontPlainWords AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontEscapeRunChecks AguaLFrontEscapeRunRead.
Import X64Words AguaL AguaLArenaPool AguaLArenaPoolAddress AguaLFrontPoolAppendFrame
  AguaLFrontPoolRoom AguaLFrontPlainRoom AguaLFrontPoolWritten AguaLFrontPlainWords
  AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontEscapeRunChecks AguaLFrontEscapeRunRead.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontPlainWritten.
Local Opaque word byte U W add sub poolTier poolIndex escapeScan escapeRunMemory.
Theorem escape_run_written m classes top ending index count old :
  PoolSmall m -> PoolRoom m top count -> U count=Z.of_nat(List.length old) -> PoolWritten m top old ->
  EscapeRunChecked m classes(poolTier top)(poolIndex top)ending index count ->
  U(add count(sub(escapeScan m classes ending index)index))=
    Z.of_nat(List.length(old++escapeRunWords m classes ending index)) /\
  PoolWritten(escapeRunMemory m classes(poolTier top)(poolIndex top)ending index count)top
    (old++escapeRunWords m classes ending index).
Proof.
  intros Small Room Count Written Checked.
  destruct(escape_run_room m classes top ending index count Small Room Checked)as[Advanced Next].
  destruct Checked as[Order[End[Dest Input]]].
  pose proof(pool_small_selected m(poolTier top)Small)as Size.
  pose proof(pool_room_small m top count Small Room)as Bound.
  assert(Base:U(add(poolIndex top)count)=U(poolIndex top)+U count).
  { rewrite add_unsigned,Z.mod_small;pose proof(pool_index_bound top);pose proof(U_range count);unfold wordModulus;lia. }
  assert(Capacity:U(poolIndex top)+Z.of_nat(List.length old)+
    Z.of_nat(List.length(escapeRunWords m classes ending index))<1099511627776).
  { rewrite <-Count,escape_run_words_length,escape_run_count by exact Order.
    unfold blockBound in Dest;apply Z.leb_le in Dest;rewrite Base,escape_run_count in Dest by exact Order;lia. }
  split;[rewrite app_length,Nat2Z.inj_add,<-Count,escape_run_words_length,escape_run_count by exact Order;lia|].
  apply(pool_written_append m _ top old(escapeRunWords m classes ending index));[exact Capacity|exact Written| |].
  - intros x Before;apply escape_run_read_frame;[repeat split;assumption|unfold wordModulus;lia|].
    left;rewrite Base,Count;exact Before.
  - intros x Inside;rewrite escape_run_read_value.
    + rewrite escape_run_words_get.
      * rewrite Base,Count;f_equal;f_equal;f_equal;lia.
      * rewrite escape_run_words_length in Inside;lia.
    + repeat split;assumption.
    + unfold wordModulus;lia.
    + rewrite Base,Count;rewrite escape_run_words_length,escape_run_count in Inside by exact Order;lia.
Qed.
Print Assumptions escape_run_written.
End AguaLFrontPlainWritten.
