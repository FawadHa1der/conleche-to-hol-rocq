(** Source-only copy0 memory facts. The actual cp0W model writes only tier
    zero. Source-high and interval bounds below are exactly the separation
    conditions in pinned PromoteCopy.cp0W_facts, not endpoint assumptions.
    Optional old-prefix reads are preserved without defaulting None to zero. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArrayWrites AguaLBceState
 AguaLArenaMemory AguaLArenaSlots AguaLArenaWriteRecord AguaLArenaWriteRecordValue
 AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolGrow0 AguaLArenaPoolCopy0Loop.
Import ListNotations X64Words AguaL AguaLArrayWrites AguaLBceState
 AguaLArenaMemory AguaLArenaSlots AguaLArenaWriteRecord AguaLArenaWriteRecordValue
 AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolGrow0 AguaLArenaPoolCopy0Loop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPoolCopy0Memory.
Local Opaque word byte U W add poolTier poolIndex.

Definition Copy0Room count m q j :=
 U q+U j+Z.of_nat count<=Z.of_nat(List.length(words m(tier0 0))) /\
 Z.of_nat(List.length(words m(tier0 0)))<1099511627776.

Theorem copy0_words_other count m q o j a : a<>tier0 0 ->
 words(copy0Words count m q o j)a=words m a.
Proof.
 revert m j;induction count as[|count IH];intros m j Other;[reflexivity|].
 cbn[copy0Words];rewrite IH by exact Other;unfold copy0Cell.
 apply words_set64_other;exact Other.
Qed.
Theorem copy0_words_size count m q o j a :
 List.length(words(copy0Words count m q o j)a)=List.length(words m a).
Proof.
 revert m j;induction count as[|count IH];intros m j;[reflexivity|].
 cbn[copy0Words];rewrite IH;unfold copy0Cell;apply size_set64.
Qed.
Theorem copy0_words_bytes count m q o j : bytes(copy0Words count m q o j)=bytes m.
Proof.
 revert m j;induction count as[|count IH];intros m j;[reflexivity|].
 cbn[copy0Words];rewrite IH;reflexivity.
Qed.
Theorem copy0_words_globals count m q o j : globals(copy0Words count m q o j)=globals m.
Proof.
 revert m j;induction count as[|count IH];intros m j;[reflexivity|].
 cbn[copy0Words];rewrite IH;reflexivity.
Qed.

Lemma copy0_cell_high_read m q o j address :
 1099511627776<=U address<2199023255552 ->
 poolRead(copy0Cell m q o j)address=poolRead m address.
Proof.
 intro High;unfold copy0Cell,poolRead;rewrite(pool_tier_high address High).
 change(readWord(set64 m(tier0 0)(add q j)(poolRead m(add o j)))
  (Tiered 0 true)(poolIndex address)=readWord m(Tiered 0 true)(poolIndex address)).
 apply read_word_set64_other;discriminate.
Qed.

Lemma copy0_step_room count m q o j : Copy0Room(Datatypes.S count)m q j ->
 U(add q j)=U q+U j /\ U(add j(W 1))=U j+1 /\
 bound(add q j)(words m(tier0 0))=true /\
 Copy0Room count(copy0Cell m q o j)q(add j(W 1)).
Proof.
 intros[Room Small];rewrite Nat2Z.inj_succ in Room.
 pose proof(U_range q)as Q;pose proof(U_range j)as J.
 assert(Address:U(add q j)=U q+U j).
 { rewrite add_unsigned;apply Z.mod_small;unfold wordModulus;lia. }
 assert(Next:U(add j(W 1))=U j+1).
 { rewrite add_unsigned,one_unsigned;apply Z.mod_small;unfold wordModulus;lia. }
 split;[exact Address|split;[exact Next|split]].
 - unfold bound;apply Z.ltb_lt;rewrite Address;lia.
 - unfold Copy0Room,copy0Cell;rewrite size_set64,Next;split;lia.
Qed.

Lemma copy0_cell_nth_other m q o j k : Z.of_nat k<>U(add q j) ->
 nth_error(words(copy0Cell m q o j)(tier0 0))k=nth_error(words m(tier0 0))k.
Proof.
 intro Other;unfold copy0Cell.
 change(nth_error(setZ(words m(tier0 0))(U(add q j))(poolRead m(add o j)))k=
  nth_error(words m(tier0 0))k).
 rewrite setZ_nonnegative by exact(proj1(U_range _));rewrite nth_setAt.
 destruct(Nat.eqb k(Z.to_nat(U(add q j))))eqn:Equal;[|reflexivity].
 apply Nat.eqb_eq in Equal;apply(f_equal Z.of_nat)in Equal.
 rewrite Z2Nat.id in Equal by exact(proj1(U_range _));contradiction.
Qed.

Theorem copy0_words_below count m q o j k : Copy0Room count m q j ->
 Z.of_nat k<U q+U j ->
 nth_error(words(copy0Words count m q o j)(tier0 0))k=nth_error(words m(tier0 0))k.
Proof.
 revert m j;induction count as[|count IH];intros m j Room Below;[reflexivity|].
 destruct(copy0_step_room count m q o j Room)as[Address[Next[Bound Tail]]].
 cbn[copy0Words];rewrite(IH _ _ Tail)by(rewrite Next;lia).
 apply copy0_cell_nth_other;rewrite Address;lia.
Qed.

Theorem copy0_words_below_read count m q o j address : Copy0Room count m q j ->
 U address<U q+U j ->
 readWord(copy0Words count m q o j)(tier0 0)address=readWord m(tier0 0)address.
Proof.
 intros Room Below;rewrite !read_word_nat;unfold readAt.
 rewrite(copy0_words_below count m q o j(Z.to_nat(U address))Room).
 - reflexivity.
 - rewrite Z2Nat.id by exact(proj1(U_range _));exact Below.
Qed.

(** The copied cell is read from the original input memory of this fold.
    Every intervening write is tier zero, while this source range is tier one. *)
Theorem copy0_words_payload count m q o j k : Copy0Room count m q j ->
 1099511627776<=U o -> U o+U j+Z.of_nat count<2199023255552 ->
 U j<=U k<U j+Z.of_nat count ->
 readWord(copy0Words count m q o j)(tier0 0)(add q k)=poolRead m(add o k).
Proof.
 revert m j;induction count as[|count IH];intros m j Room High End Inside;
 [cbn[Z.of_nat]in Inside;lia|].
 destruct(copy0_step_room count m q o j Room)as[Address[Next[Bound Tail]]].
 rewrite Nat2Z.inj_succ in End,Inside;cbn[copy0Words].
 destruct(Z.eq_dec(U k)(U j))as[Same|Later].
 - assert(Equal:k=j)by(apply U_injective;exact Same);subst k.
   rewrite(copy0_words_below_read count(copy0Cell m q o j)q o(add j(W 1))(add q j)Tail).
   + unfold copy0Cell;rewrite read_word_here by exact Bound;reflexivity.
   + rewrite Address,Next;lia.
 - rewrite(IH _ _ Tail High).
   + apply copy0_cell_high_read.
     assert(Source:U(add o k)=U o+U k).
     { rewrite add_unsigned;apply Z.mod_small;pose proof(U_range o);pose proof(U_range k);
       unfold wordModulus;lia. }
     pose proof(U_range k);rewrite Source;lia.
   + rewrite Next;lia.
   + rewrite Next;lia.
Qed.

Lemma cp0W_initial_room m q length :
 U q+U length<=Z.of_nat(List.length(words m(tier0 0))) ->
 Z.of_nat(List.length(words m(tier0 0)))<1099511627776 ->
 Copy0Room(Z.to_nat(U length))m q(W 0).
Proof.
 intros Capacity Small;unfold Copy0Room;rewrite zero_unsigned,Z2Nat.id by exact(proj1(U_range _)).
 split;lia.
Qed.

Theorem cp0W_old_prefix m q o length k :
 U q+U length<=Z.of_nat(List.length(words m(tier0 0))) ->
 Z.of_nat(List.length(words m(tier0 0)))<1099511627776 -> Z.of_nat k<U q ->
 nth_error(words(cp0W m q o length(W 0))(tier0 0))k=nth_error(words m(tier0 0))k.
Proof.
 intros Capacity Small Before;unfold cp0W;rewrite zero_unsigned,Z.sub_0_r.
 apply copy0_words_below;[exact(cp0W_initial_room m q length Capacity Small)|rewrite zero_unsigned;lia].
Qed.

Theorem cp0W_other m q o length j a : a<>tier0 0 ->
 words(cp0W m q o length j)a=words m a.
Proof. unfold cp0W;apply copy0_words_other. Qed.
Theorem cp0W_size m q o length j a :
 List.length(words(cp0W m q o length j)a)=List.length(words m a).
Proof. unfold cp0W;apply copy0_words_size. Qed.
Theorem cp0W_bytes m q o length j : bytes(cp0W m q o length j)=bytes m.
Proof. unfold cp0W;apply copy0_words_bytes. Qed.
Theorem cp0W_globals m q o length j : globals(cp0W m q o length j)=globals m.
Proof. unfold cp0W;apply copy0_words_globals. Qed.

Theorem cp0W_original_payload m q o length k :
 U q+U length<=Z.of_nat(List.length(words m(tier0 0))) ->
 Z.of_nat(List.length(words m(tier0 0)))<1099511627776 ->
 1099511627776<=U o -> U o+U length<2199023255552 -> U k<U length ->
 readWord(cp0W m q o length(W 0))(tier0 0)(add q k)=poolRead m(add o k).
Proof.
 intros Capacity Small High End Inside;unfold cp0W;rewrite zero_unsigned,Z.sub_0_r.
 apply copy0_words_payload.
 - exact(cp0W_initial_room m q length Capacity Small).
 - exact High.
 - rewrite zero_unsigned,Z2Nat.id by exact(proj1(U_range _));lia.
 - rewrite zero_unsigned,Z2Nat.id by exact(proj1(U_range _));pose proof(U_range k);lia.
Qed.

Lemma pool_read_low m address : U address<1099511627776 ->
 poolRead m address=readWord m(tier0 0)address.
Proof.
 intro Low;unfold poolRead;rewrite(pool_tier_low address Low).
 change(readWord m(tier0 0)(poolIndex address)=readWord m(tier0 0)address).
 f_equal;apply U_injective;rewrite pool_index_unsigned;apply Z.mod_small;pose proof(U_range address);lia.
Qed.

End AguaLArenaPoolCopy0Memory.
Print Assumptions AguaLArenaPoolCopy0Memory.copy0_words_below.
Print Assumptions AguaLArenaPoolCopy0Memory.copy0_words_payload.
Print Assumptions AguaLArenaPoolCopy0Memory.cp0W_original_payload.
