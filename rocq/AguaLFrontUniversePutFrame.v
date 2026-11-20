(** Universe-list hydration writes only POOL and CTL[0]. This exact frame
    preserves complete source-ID tables and every unrelated arena array. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord
 AguaLFrontStringWriteFrame AguaLFrontUniversePutModel.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord
 AguaLFrontStringWriteFrame AguaLFrontUniversePutModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniversePutFrame.
Theorem string_write_frame_refl m:StringWriteFrame m m.
Proof. constructor;intros;reflexivity. Qed.
Theorem string_write_frame_trans a b c:StringWriteFrame a b->StringWriteFrame b c->StringWriteFrame a c.
Proof.
 intros A B;constructor;intros.
 - rewrite(string_frame_bytes _ _ B),(string_frame_bytes _ _ A);reflexivity.
 - rewrite(string_frame_globals _ _ B),(string_frame_globals _ _ A);reflexivity.
 - rewrite(string_frame_sizes _ _ B),(string_frame_sizes _ _ A);reflexivity.
 - rewrite(string_frame_arrays _ _ B)by assumption;apply(string_frame_arrays _ _ A);assumption.
 - rewrite(string_frame_control _ _ B)by assumption;apply(string_frame_control _ _ A);assumption.
Qed.
Local Opaque U W add.
Theorem universe_put_pool_frame m tier i value:StringWriteFrame m(set64 m(tierA 0 tier)i value).
Proof.
 constructor;intros;try reflexivity.
 - apply size_set64.
 - apply words_set64_other;intro Same;apply(f_equal arr)in Same;cbn[tierA arr]in Same;contradiction.
Qed.
Theorem universe_put_finish_frame m value:StringWriteFrame m(set64 m(tier0 1)(W 0)value).
Proof.
 constructor;intros;try reflexivity.
 - apply size_set64.
 - apply words_set64_other;assumption.
 - apply read_word_set64_index;congruence.
Qed.
Definition universePutMemory next:=match next with UniversePutDone _ after|UniversePutMore _ _ after=>after end.
Theorem universe_put_next_frame m top tier index cursor count next:
 universePutNext m top tier index cursor count=Some next->StringWriteFrame m(universePutMemory next).
Proof.
 unfold universePutNext,universePutNumberModel,universePutAppendModel,universePutFinishModel.
 repeat match goal with
 | |- context[if ?b then _ else _]=>destruct b eqn:?
 | |- context[match ?o with Some _=>_ |None=>_ end]=>destruct o eqn:?
 end;try discriminate;intro Run;injection Run as Next;subst next;cbn[universePutMemory];
 try apply universe_put_pool_frame;try apply universe_put_finish_frame;apply string_write_frame_refl.
Qed.
Theorem universe_put_fuel_frame fuel m top tier index cursor count returned final:
 universePutFuel fuel m top tier index cursor count=Some(returned,final)->StringWriteFrame m final.
Proof.
 revert m cursor count returned final;induction fuel as[|fuel IH];intros m cursor count returned final Run;[discriminate|].
 cbn[universePutFuel]in Run.
 destruct(universePutNext m top tier index cursor count)as[next|]eqn:Next;[|discriminate].
 pose proof(universe_put_next_frame m top tier index cursor count next Next)as Frame.
 destruct next as[done after|cursor' count' after];cbn[universePutMemory]in Frame.
 - injection Run as Count Final;subst returned final;exact Frame.
 - eapply string_write_frame_trans;[exact Frame|eapply IH;exact Run].
Qed.
Theorem universe_put_model_frame fuel m start values final:
 universePutModel fuel m start=Some(values,final)->StringWriteFrame m final.
Proof.
 unfold universePutModel;destruct(_ <? _);[discriminate|].
 destruct(universePutFuel _ _ _ _ _ _ _)as[[count after]|]eqn:Loop;[|discriminate].
 intro Run;injection Run as Values Final;subst final;eapply universe_put_fuel_frame;exact Loop.
Qed.
End AguaLFrontUniversePutFrame.
Print Assumptions AguaLFrontUniversePutFrame.universe_put_model_frame.
