(** The complete decimal allocator writes only pool words and CTL[0];
    all input bytes, other arena tables, control words and capacities are fixed. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLFrontStringWriteFrame AguaLFrontUniversePutFrame
 AguaLFrontDecChunkModel AguaLFrontNatMadModel AguaLFrontNatMadFrame AguaLFrontNatDecModel.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLFrontStringWriteFrame AguaLFrontUniversePutFrame
 AguaLFrontDecChunkModel AguaLFrontNatMadModel AguaLFrontNatMadFrame AguaLFrontNatDecModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatDecFrame.
Theorem nat_dec_append_frame m tier base count carry next final:
 natDecAppendModel m tier base count carry=Some(next,final)->StringWriteFrame m final.
Proof.
 unfold natDecAppendModel;destruct(eqb _ _);[|destruct(_<=?_);[discriminate|destruct(bound _ _);[|discriminate]]];
 intro Run;injection Run as Next Final;subst final;[apply string_write_frame_refl|apply universe_put_pool_frame].
Qed.
Theorem nat_dec_next_frame fuel m offset count cursor ending tier base next cursor' final:
 natDecNext fuel m offset count cursor ending tier base=Some(next,cursor',final)->StringWriteFrame m final.
Proof.
 unfold natDecNext,natDecCalculateModel;destruct(decChunkModel _ _ _ _ _ _ _)as[[chunk power]|];[|discriminate].
 destruct(natMadModel _ _ _ _ _ _ _ _ _)as[[carry after]|]eqn:Mad;[|discriminate].
 destruct(natDecAppendModel _ _ _ _ _)as[[size result]|]eqn:Append;[|discriminate].
 intro Run;injection Run as Next Cursor Final;subst final.
 eapply string_write_frame_trans;[exact(proj1(nat_mad_model_frame _ _ _ _ _ _ _ _ _ _ _ Mad))|eapply nat_dec_append_frame;exact Append].
Qed.
Theorem nat_dec_loop_frame fuel m offset count cursor ending tier base next final:
 natDecLoopModel fuel m offset count cursor ending tier base=Some(next,final)->StringWriteFrame m final.
Proof.
 revert m count cursor next final;induction fuel as[|fuel IH];intros m count cursor next final Run;[discriminate|].
 cbn[natDecLoopModel]in Run;destruct(U cursor<?U ending);[|injection Run as Next Final;subst final;apply string_write_frame_refl].
 destruct(natDecNext _ _ _ _ _ _ _ _)as[[[size cursor']after]|]eqn:Next;[|discriminate].
 eapply string_write_frame_trans;[eapply nat_dec_next_frame;exact Next|eapply IH;exact Run].
Qed.
Theorem nat_dec_model_frame fuel m start ending values final:
 natDecModel fuel m start ending=Some(values,final)->StringWriteFrame m final.
Proof.
 unfold natDecModel;destruct(getZ _ _)as[offset|];[|discriminate].
 destruct(_<?_);[discriminate|].
 destruct(natDecLoopModel _ _ _ _ _ _ _ _)as[[count after]|]eqn:Loop;[|discriminate].
 unfold natDecFinishModel;destruct(bound _ _);[|discriminate].
 intro Run;injection Run as Values Final;subst final.
 eapply string_write_frame_trans;[eapply nat_dec_loop_frame;exact Loop|apply universe_put_finish_frame].
Qed.
End AguaLFrontNatDecFrame.
Print Assumptions AguaLFrontNatDecFrame.nat_dec_model_frame.
