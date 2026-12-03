(** Source-only draft outside the frozen enclosing-call packet. Earlier
    records are read from the original memory only after proving that every
    value-group write is above them, including word-arithmetic bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLErecVgCode.
From ConLeche Require Import AguaLErecVgWrites.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLErecVgCode AguaLErecVgWrites.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecVgReadback.
Definition PreservesBelow before after frontier := forall query,U query<U frontier ->
 readWord after(tier0 136)query=readWord before(tier0 136)query.
Definition frozenMemory m base pointer kind :=
 fold_left(fun current offset=>set64 current(tier0 136)(add base(W offset))
  (readWord m(tier0 136)(add pointer(W offset))))[1;2;3;4;5](set64 m(tier0 136)base kind).
Local Opaque U W add readWord set64.
Lemma offset_value base offset : 0<=offset->U base+offset<wordModulus->
 U(add base(W offset))=U base+offset.
Proof.
 intros Nonnegative Small;pose proof(U_range base).
 rewrite add_unsigned,U_W.
 rewrite(Z.mod_small offset wordModulus)by lia;apply Z.mod_small;lia.
Qed.
Lemma head_prefix m base kind : PreservesBelow m(set64 m(tier0 136)base kind)base.
Proof.
 intros query Earlier;apply read_word_set64_index.
 intro Equal;apply(f_equal U)in Equal;lia.
Qed.
Lemma set_offset before current base offset value :
 PreservesBelow before current base->0<=offset->U base+offset<wordModulus->
 PreservesBelow before(set64 current(tier0 136)(add base(W offset))value)base.
Proof.
 intros Frame Nonnegative Small query Earlier.
 pose proof(offset_value base offset Nonnegative Small)as Address.
 rewrite read_word_set64_index;[apply Frame;exact Earlier|].
 intro Equal;apply(f_equal U)in Equal;lia.
Qed.
Lemma field_below pointer base offset :
 U pointer+8<=U base->0<=offset<=5->U(add pointer(W offset))<U base.
Proof.
 intros Owned Offset;pose proof(U_range base).
 rewrite offset_value by lia;lia.
Qed.
Lemma one before current base pointer offset :
 PreservesBelow before current base->U pointer+8<=U base->0<=offset<=5->
 vgSet current base pointer offset=set64 current(tier0 136)(add base(W offset))
  (readWord before(tier0 136)(add pointer(W offset))).
Proof.
 intros Frame Owned Offset;unfold vgSet;rewrite Frame;[reflexivity|].
 exact(field_below pointer base offset Owned Offset).
Qed.
Lemma chain before offsets base pointer :
 Forall(fun offset=>0<=offset<=5)offsets->
 U base+6<wordModulus->U pointer+8<=U base->
 forall current,PreservesBelow before current base->
 fold_left(fun m offset=>vgSet m base pointer offset)offsets current=
 fold_left(fun m offset=>set64 m(tier0 136)(add base(W offset))
  (readWord before(tier0 136)(add pointer(W offset))))offsets current/\
 PreservesBelow before(fold_left(fun m offset=>vgSet m base pointer offset)offsets current)base.
Proof.
 intro Offsets;induction Offsets as[|offset rest Offset Rest IH];intros Small Owned current Frame.
 - split;[reflexivity|exact Frame].
 - cbn[fold_left];rewrite(one before current base pointer offset Frame Owned Offset).
   apply IH;[exact Small|exact Owned|apply set_offset;[exact Frame|lia|lia]].
Qed.
Theorem readback m base pointer kind :
 U base+6<wordModulus->U pointer+8<=U base->
 vgMemory m base pointer kind=frozenMemory m base pointer kind/\
 PreservesBelow m(vgMemory m base pointer kind)base.
Proof.
 intros Small Owned.
 change(fold_left(fun current offset=>vgSet current base pointer offset)[1;2;3;4;5]
  (set64 m(tier0 136)base kind)=frozenMemory m base pointer kind/\
  PreservesBelow m(fold_left(fun current offset=>vgSet current base pointer offset)[1;2;3;4;5]
   (set64 m(tier0 136)base kind))base).
 unfold frozenMemory;apply chain;[repeat constructor;lia|exact Small|exact Owned|apply head_prefix].
Qed.
Theorem execution p interpreter s signal final :
 step p interpreter vgWrites s=Ok(signal,final)->
 U(locals s 2%nat)+6<wordModulus->U(locals s 0%nat)+8<=U(locals s 2%nat)->
 signal=Returned[locals s 2%nat]/\
 heap final=frozenMemory(heap s)(locals s 2%nat)(locals s 0%nat)(locals s 1%nat)/\
 PreservesBelow(heap s)(heap final)(locals s 2%nat).
Proof.
 intros Run Small Owned.
 destruct(AguaLErecVgWrites.execution p interpreter s signal final Run)as[Signal Final].
 destruct(readback(heap s)(locals s 2%nat)(locals s 0%nat)(locals s 1%nat)Small Owned)as[Readback Prefix].
 rewrite Final;cbn[heap];split;[exact Signal|split;assumption].
Qed.
End AguaLErecVgReadback.
Print Assumptions AguaLErecVgReadback.execution.
