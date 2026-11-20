(** Every branch of one real object-list iteration, including all checked
    byte reads and the nested child declaration invocation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe AguaLFrontObjectListCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe AguaLFrontObjectListCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontObjectListIteration.
Local Opaque word byte U W B UB add eqb evalBin.
Lemma object_list_fail p call s:step p call objectListFail s=Ok(Returned[W 0],s).
Proof. reflexivity. Qed.
Theorem object_list_element p call child value s:
 invoke p call child[locals s 0%nat]s=Ok([value(heap s)(locals s 0%nat)],s)->
 step p call(objectListElement child)s=Ok(objectListElementModel value s).
Proof.
 intro Call;unfold objectListElement,objectListElementModel;cbn[step evalC evalE evalCmp bind].
 destruct(eqb(locals s 2%nat)(W 0));cbn[bind];[rewrite object_list_fail;reflexivity|].
 cbn[step evalArgs evalE bind];rewrite Call;cbn[bind setLocs hd tl setLoc locals Nat.eqb].
 cbn[step evalC evalE evalCmp bind setLoc locals Nat.eqb].
 destruct(eqb(value(heap s)(locals s 0%nat))(W 0));cbn[bind];[rewrite object_list_fail;reflexivity|].
 cbn[step evalC evalE evalCmp bind setLoc locals Nat.eqb].
 destruct(U(value(heap s)(locals s 0%nat))<=?U(locals s 0%nat));cbn[bind];[rewrite object_list_fail;reflexivity|].
 cbn[objectListSave objectListNext step evalE bind setLoc locals Nat.eqb];reflexivity.
Qed.
Theorem object_list_cases p call child value s:
 invoke p call child[locals s 0%nat]s=Ok([value(heap s)(locals s 0%nat)],s)->
 step p call(objectListCases child)s=Ok(objectListCasesModel value s).
Proof.
 intro Call;unfold objectListCases,objectListCasesModel,objectListWhitespace;
 cbn[step evalC evalE evalCmp bind].
 destruct(eqb(locals s 3%nat)(W 32)),(eqb(locals s 3%nat)(W 9)),(eqb(locals s 3%nat)(W 13));
 cbn[bind orb];try reflexivity.
 cbn[step evalC evalE evalCmp bind];destruct(eqb(locals s 3%nat)(W 93));cbn[bind].
 - unfold objectListClose;cbn[step evalC evalE evalCmp bind];
   destruct(negb(eqb(locals s 2%nat)(W 0))),(negb(eqb(locals s 1%nat)(W 0)));
   cbn[andb bind];try rewrite object_list_fail;cbn[bind step evalArgs evalE];reflexivity.
 - cbn[step evalC evalE evalCmp bind];destruct(eqb(locals s 3%nat)(W 44));cbn[bind].
   + unfold objectListComma;cbn[step evalC evalE evalCmp bind];destruct(negb(eqb(locals s 2%nat)(W 0)));cbn[bind];
     [rewrite object_list_fail;reflexivity|reflexivity].
   + cbn[step evalC evalE evalCmp bind];destruct(eqb(locals s 3%nat)(W 123));cbn[bind];
     [apply object_list_element;exact Call|apply object_list_fail].
Qed.
Theorem object_list_iteration p call child value s:
 U(locals s 0%nat)<U(len8(heap s)243)->
 (forall t index,heap t=heap s->invoke p call child[index]t=Ok([value(heap s)index],t))->
 step p call(objectListIteration child)s=Ok(objectListIterationModel value s).
Proof.
 intros Inside Calls;unfold objectListIteration,objectListIterationModel;cbn[step evalE bind].
 pose proof(len8_no_larger(heap s)243);pose proof(U_range(locals s 0%nat)).
 destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(locals s 0%nat))ltac:(lia))as[b Read].
 unfold ld8,mapResult,checked,getD;rewrite Read;cbn[bind].
 apply object_list_cases;apply Calls;reflexivity.
Qed.
End AguaLFrontObjectListIteration.
Print Assumptions AguaLFrontObjectListIteration.object_list_iteration.
