(** Finite execution of the actual UTF-8 validation loop follows from
    checked ASCII scans and positive bounded character consumption. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode
 AguaLFrontUtf8ValidTail AguaLFrontUtf8ValidIteration AguaLFrontUtf8ValidLoop
 AguaLFrontUtf8ValidComplete AguaLFrontUtf8ValidProgress.
Import ListNotations X64Words AguaL AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode
 AguaLFrontUtf8ValidTail AguaLFrontUtf8ValidIteration AguaLFrontUtf8ValidLoop
 AguaLFrontUtf8ValidComplete AguaLFrontUtf8ValidProgress.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8ValidLoopComplete.
Local Opaque word byte U W B UB add sub utf8ValidIteration utf8ValidStepModel.
Theorem utf8_valid_loop_exists p classes name fuel s:
 lookup p name=Some exactUtf8Char ->
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 U(locals s 1%nat)+4<wordModulus ->
 (Z.to_nat(U(locals s 1%nat)-U(locals s 0%nat))+1<fuel)%nat ->
 exists q t,exec p fuel(utf8ValidLoop classes name)s=Ok(q,t).
Proof.
 intro Name;pose proof(utf8_char_contract p name Name)as Char.
 revert s;induction fuel as[|fuel IH];intros s Bound Room Enough;[lia|].
 destruct fuel as[|fuel];[lia|].
 change(exists q t,step p(exec p(Datatypes.S fuel))(utf8ValidLoop classes name)s=Ok(q,t)).
 unfold utf8ValidLoop;cbn[step evalC evalE evalCmp bind].
 destruct(U(locals s 0%nat)<?U(locals s 1%nat))eqn:Inside;cbn[bind];[|eauto].
 apply Z.ltb_lt in Inside.
 destruct(utf8_valid_iteration_exists p fuel classes name s Name Inside Bound Room)as[q[t Body]].
 rewrite Body;cbn[bind].
 destruct(utf8_valid_iteration p(Datatypes.S fuel)classes name s q t Char Body)as[Heap[End Post]].
 destruct(utf8ValidStepModel(heap s)classes(locals s 0%nat)(locals s 1%nat))as[value|next]eqn:Step.
 - subst q;eauto.
 - destruct Post as[Normal Index];subst q;apply IH;rewrite ?Heap,?End,?Index;try assumption.
   destruct(utf8_valid_step_progress(heap s)classes(locals s 0%nat)(locals s 1%nat)next
    Inside Bound Room Step)as[Advance NextBound].
   assert(Current:Z.of_nat(Z.to_nat(U(locals s 1%nat)-U(locals s 0%nat)))=
    U(locals s 1%nat)-U(locals s 0%nat))by(rewrite Z2Nat.id;lia).
   assert(Next:Z.of_nat(Z.to_nat(U(locals s 1%nat)-U next))=
    U(locals s 1%nat)-U next)by(rewrite Z2Nat.id;lia);lia.
Qed.
Theorem utf8_valid_body_exists p classes name fuel s:
 lookup p name=Some exactUtf8Char ->
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 U(locals s 1%nat)+4<wordModulus ->
 (Z.to_nat(U(locals s 1%nat)-U(locals s 0%nat))+1<Datatypes.S fuel)%nat ->
 exists q t,step p(exec p fuel)(utf8ValidBody classes name)s=Ok(q,t).
Proof.
 intros Name Bound Room Enough.
 destruct(utf8_valid_loop_exists p classes name(Datatypes.S fuel)s Name Bound Room Enough)as[q[t Loop]].
 destruct(utf8_valid_loop p classes name(utf8_char_contract p name Name)(Datatypes.S fuel)s q t Loop)
 as[value[Model[Heap[End[Done|[Normal One]]]]]].
 - subst q;unfold utf8ValidBody;cbn[step];change(step p(exec p fuel)(utf8ValidLoop classes name)s=Ok(Returned[value],t))in Loop.
   rewrite Loop;cbn[bind];eauto.
 - subst q;unfold utf8ValidBody;cbn[step];change(step p(exec p fuel)(utf8ValidLoop classes name)s=Ok(Normal,t))in Loop.
   rewrite Loop;cbn[bind step evalArgs evalE];eauto.
Qed.
End AguaLFrontUtf8ValidLoopComplete.
Print Assumptions AguaLFrontUtf8ValidLoopComplete.utf8_valid_body_exists.
