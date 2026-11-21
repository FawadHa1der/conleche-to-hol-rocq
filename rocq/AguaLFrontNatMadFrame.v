(** Natural-limb multiply/add writes only pool cells. Input bytes, all arena
    records/metadata, and the allocation frontier are exactly preserved. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaWriteRecord
 AguaLFrontStringWriteFrame AguaLFrontUniversePutFrame AguaLFrontNatMadModel.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaWriteRecord
 AguaLFrontStringWriteFrame AguaLFrontUniversePutFrame AguaLFrontNatMadModel.
Unset Implicit Arguments.
Module AguaLFrontNatMadFrame.
Theorem nat_mad_next_frame m offset multiplier carry position tier base value final:
 natMadNext m offset multiplier carry position tier base=Some(value,final)->
 StringWriteFrame m final /\poolTop final=poolTop m.
Proof.
 unfold natMadNext;destruct(getZ _ _)as[x|];[|discriminate].
 destruct(bound _ _);[|discriminate];intro E;injection E as Value Final;subst final;split.
 - apply universe_put_pool_frame.
 - unfold poolTop;apply read_word_set64_other;intro E;apply(f_equal arr)in E;discriminate.
Qed.
Theorem nat_mad_model_frame fuel m offset length multiplier carry position tier base value final:
 natMadModel fuel m offset length multiplier carry position tier base=Some(value,final)->
 StringWriteFrame m final /\poolTop final=poolTop m.
Proof.
 revert m carry position value final;induction fuel as[|fuel IH];intros m carry position value final Model;[discriminate|].
 cbn[natMadModel]in Model;destruct(U position<?U length)%Z.
 - destruct(natMadNext m offset multiplier carry position tier base)as[[next after]|]eqn:Next;[|discriminate].
   destruct(nat_mad_next_frame _ _ _ _ _ _ _ _ _ Next)as[Frame Top].
   destruct(IH _ _ _ _ _ Model)as[Frame' Top'];split.
   + apply string_write_frame_trans with(b:=after);assumption.
   + now rewrite Top',Top.
 - injection Model as Value Final;subst final;split;[apply string_write_frame_refl|reflexivity].
Qed.
End AguaLFrontNatMadFrame.
Print Assumptions AguaLFrontNatMadFrame.nat_mad_model_frame.
