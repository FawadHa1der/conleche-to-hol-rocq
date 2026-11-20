(** Every continuing object-list step advances its bounded machine-word
    cursor; all paths preserve the physical heap and singleton return ABI. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontObjectListCode AguaLFrontDeclResult.
Import ListNotations X64Words AguaL AguaLFrontObjectListCode AguaLFrontDeclResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontObjectListProgress.
Local Opaque word byte U W B UB add eqb.
Theorem object_list_progress value s next:
 U(locals s 0%nat)<U(len8(heap s)243)->objectListIterationModel value s=(Normal,next)->
 U(locals s 0%nat)<U(locals next 0%nat).
Proof.
 intro Inside;assert(Advance:U(add(locals s 0%nat)(W 1))=U(locals s 0%nat)+1).
 { rewrite add_unsigned;change(U(W 1))with 1;rewrite Z.mod_small;
   pose proof(U_range(locals s 0%nat));pose proof(U_range(len8(heap s)243));lia. }
 unfold objectListIterationModel,objectListCasesModel,objectListElementModel;
 cbn[setLoc locals heap Nat.eqb].
 repeat match goal with|-context[if ?test then _ else _]=>destruct test eqn:? end;
 intro Step;try discriminate;inversion Step;subst;cbn[objectListNext setLoc locals Nat.eqb].
 all:first[rewrite Advance;lia|apply Z.leb_gt;assumption].
Qed.
Theorem object_list_heap value s:heap(snd(objectListIterationModel value s))=heap s.
Proof.
 unfold objectListIterationModel,objectListCasesModel,objectListElementModel;
 cbn[setLoc locals heap Nat.eqb];repeat match goal with|-context[if ?test then _ else _]=>destruct test end;reflexivity.
Qed.
Theorem object_list_signal value s:fst(objectListIterationModel value s)<>Broke.
Proof.
 unfold objectListIterationModel,objectListCasesModel,objectListElementModel;
 cbn[setLoc locals heap Nat.eqb];repeat match goal with|-context[if ?test then _ else _]=>destruct test end;discriminate.
Qed.
Theorem object_list_result value s values last:
 objectListIterationModel value s=(Returned values,last)->oneWord values.
Proof.
 unfold objectListIterationModel,objectListCasesModel,objectListElementModel;
 cbn[setLoc locals heap Nat.eqb];repeat match goal with|-context[if ?test then _ else _]=>destruct test end;
 intro Return;inversion Return;reflexivity.
Qed.
End AguaLFrontObjectListProgress.
Print Assumptions AguaLFrontObjectListProgress.object_list_progress.
