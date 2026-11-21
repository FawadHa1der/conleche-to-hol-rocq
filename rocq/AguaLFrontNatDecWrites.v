(** The actual append branch and allocation publication refine their checked
    physical transitions, preserving the outer decimal-loop locals. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontNatDecCode AguaLFrontNatDecModel.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontNatDecCode AguaLFrontNatDecModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatDecWrites.
Local Opaque U W add.
Theorem nat_dec_append p k s signal final:step p k natDecAppend s=Ok(signal,final)->
 signal=Normal /\natDecAppendModel(heap s)(locals s 9)(locals s 10)(locals s 3)(locals s 8)=Some(locals final 3,heap final) /\
 forall j,j<>3%nat->locals final j=locals s j.
Proof.
 intro Run;cbn[natDecAppend step evalC evalE evalCmp evalBin bind]in Run;unfold natDecAppendModel.
 destruct(eqb(locals s 8)(W 0))eqn:Zero;cbn[step bind]in Run.
 - injection Run as Signal Final;subst signal final;repeat split;reflexivity.
 - destruct(U(len64(heap s)(tierA 0(locals s 9)))<=?U(add(locals s 10)(locals s 3)))eqn:Capacity;
   cbn[step evalE evalBin bind]in Run;[discriminate|].
   destruct(bound(add(locals s 10)(locals s 3))(words(heap s)(tierA 0(locals s 9))))eqn:Bound;
   cbn[bind step evalE evalBin setHeap heap]in Run;[|discriminate].
   injection Run as Signal Final;subst signal final;split;[reflexivity|split;[reflexivity|]].
   intros j Different;cbn[setLoc setHeap locals];rewrite(proj2(Nat.eqb_neq _ _)Different);reflexivity.
Qed.
Theorem nat_dec_finish p k s signal final:step p k natDecFinish s=Ok(signal,final)->
 signal=Returned[locals s 2;locals s 3] /\locals final=locals s /\natDecFinishModel(heap s)(locals s 2)(locals s 3)=Some(heap final).
Proof.
 intro Run;cbn[natDecFinish step evalE evalBin bind]in Run;unfold natDecFinishModel.
 destruct(bound(W 0)(words(heap s)(tier0 1)))eqn:Bound;cbn[bind step evalArgs evalE evalBin setHeap heap locals]in Run;[|discriminate].
 injection Run as Signal Final;subst signal final;repeat split;reflexivity.
Qed.
End AguaLFrontNatDecWrites.
Print Assumptions AguaLFrontNatDecWrites.nat_dec_append.
Print Assumptions AguaLFrontNatDecWrites.nat_dec_finish.
