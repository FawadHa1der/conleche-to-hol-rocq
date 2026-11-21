(** Allocated parameter slices remain readable across append-only vector
    growth. Bounds use the actual physical count header and exclude wrapping. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom
 AguaLFrontParamPutValues AguaLFrontParamPutPrefix.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom AguaLFrontParamPutValues AguaLFrontParamPutPrefix.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamSlice.
Definition ParamSlice m base count:=U base+U count<=U(readWord m(tier0 68)(W 0)).
Local Opaque U W add.
Lemma param_slice_room m base count:ParamReady m->ParamSlice m base count->ParamRoom m base count.
Proof. intros[Small Ready]Slice;unfold ParamSlice in Slice;unfold ParamRoom;lia. Qed.
Theorem param_slice_words_frame m final base count:
 ParamReady m->ParamSlice m base count->ParamPrefix m final(readWord m(tier0 68)(W 0))->
 paramWords final base count=paramWords m base count.
Proof.
 intros Ready Slice Prefix;unfold paramWords;apply map_ext_in;intros n InN;apply in_seq in InN.
 assert(Index:0<=Z.of_nat n<U count).
 { pose proof(U_range count);rewrite <-(Z2Nat.id(U count))by lia;lia. }
 pose proof(param_slice_room m base count Ready Slice)as Room.
 rewrite Prefix;[reflexivity|].
 rewrite(proj2(param_entry_unsigned m base count n(proj1 Ready)Room ltac:(lia))).
 unfold ParamSlice in Slice;pose proof(U_range base);lia.
Qed.
Theorem param_slice_monotone m final base count:
 ParamSlice m base count->U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0))->ParamSlice final base count.
Proof. unfold ParamSlice;lia. Qed.
End AguaLFrontParamSlice.
Print Assumptions AguaLFrontParamSlice.param_slice_words_frame.
