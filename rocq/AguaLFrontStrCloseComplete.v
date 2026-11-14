(** Finite execution of the actual closing-quote loop follows from its
    guarded byte reads and strictly advancing continued iterations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontStrCloseCode
 AguaLFrontStrCloseSafe AguaLFrontStrCloseProgress AguaLFrontStrCloseIteration
 AguaLFrontStrCloseLoop AguaLFrontStrCloseExecution.
Import ListNotations X64Words AguaL AguaLFrontStrCloseCode AguaLFrontStrCloseSafe
 AguaLFrontStrCloseProgress AguaLFrontStrCloseIteration AguaLFrontStrCloseLoop AguaLFrontStrCloseExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrCloseComplete.
Local Opaque word byte U W B UB add sub len8 strCloseIteration strCloseStepModel.
Theorem str_close_loop_exists p classes fuel s :
 (Z.to_nat(U(len8(heap s)243)-U(locals s 0%nat))<fuel)%nat ->
 exists q t,exec p fuel(strCloseLoop classes)s=Ok(q,t).
Proof.
 revert s;induction fuel as[|fuel IH];intros s Enough;[lia|].
 change(exists q t,step p(exec p fuel)(strCloseLoop classes)s=Ok(q,t)).
 unfold strCloseLoop;cbn[step evalC evalE evalCmp bind].
 destruct(U(locals s 0%nat)<?U(len8(heap s)243))eqn:Inside;cbn[bind];[|eauto].
 apply Z.ltb_lt in Inside.
 destruct(str_close_iteration_complete p(exec p fuel)classes s Inside)as[q[t Body]].
 rewrite Body;cbn[bind].
 destruct(str_close_iteration p(exec p fuel)classes s q t Body)as[Heap Post].
 destruct(strCloseStepModel(heap s)classes(locals s 0%nat))as[value|next]eqn:Step.
 - subst q;eauto.
 - destruct Post as[Normal Index];subst q;apply IH;rewrite Heap,Index.
   destruct(str_close_step_progress(heap s)classes(locals s 0%nat)next Inside Step)as[Advance Bound].
   assert(Current:Z.of_nat(Z.to_nat(U(len8(heap s)243)-U(locals s 0%nat)))=
    U(len8(heap s)243)-U(locals s 0%nat))by(rewrite Z2Nat.id;lia).
   assert(Next:Z.of_nat(Z.to_nat(U(len8(heap s)243)-U next))=
    U(len8(heap s)243)-U next)by(rewrite Z2Nat.id;lia).
   lia.
Qed.
Theorem str_close_body_exists p classes fuel s :
 (Z.to_nat(U(len8(heap s)243)-U(locals s 0%nat))<Datatypes.S fuel)%nat ->
 exists q t,step p(exec p fuel)(strCloseBody classes)s=Ok(q,t).
Proof.
 intro Enough;destruct(str_close_loop_exists p classes(Datatypes.S fuel)s Enough)as[q[t Loop]].
 destruct(str_close_loop p classes(Datatypes.S fuel)s q t Loop)as[value[Model[Heap[Done|[Normal Zero]]]]].
 - subst q;unfold strCloseBody;cbn[step];change(step p(exec p fuel)(strCloseLoop classes)s=Ok(Returned[value],t))in Loop.
   rewrite Loop;cbn[bind];eauto.
 - subst q;unfold strCloseBody;cbn[step];change(step p(exec p fuel)(strCloseLoop classes)s=Ok(Normal,t))in Loop.
   rewrite Loop;cbn[bind step evalArgs evalE];eauto.
Qed.
End AguaLFrontStrCloseComplete.
Print Assumptions AguaLFrontStrCloseComplete.str_close_body_exists.
