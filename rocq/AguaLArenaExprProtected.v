(** Actual constructor footprints preserve every other expression record,
    including concrete numeric limb and UTF-8 string pool readback. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPairFields
 AguaLArenaPool AguaLArenaProtectedObservations AguaLArenaProtectedPool AguaLArenaProtectedNameStores
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPairFields
 AguaLArenaPool AguaLArenaProtectedObservations AguaLArenaProtectedPool AguaLArenaProtectedNameStores
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprProtected.
Theorem protected_expr_pool_words c m mf offset length:ConstructorFrame c m mf->
 exprPoolWords mf offset length=exprPoolWords m offset length.
Proof. intro Frame;unfold exprPoolWords;apply map_ext;intro i;apply protected_pool_read with(c:=c);exact Frame. Qed.
Theorem protected_expr_literal c m mf t i:c<>CLit->ConstructorFrame c m mf->
 physicalExprLiteral mf t i=physicalExprLiteral m t i.
Proof.
 intros Different Frame;unfold physicalExprLiteral.
 rewrite !(protected_constructor_field c CLit m mf t i _ Different Frame).
 rewrite(protected_expr_pool_words c m mf _ _ Frame),(protected_name_pool c m mf Frame);reflexivity.
Qed.
Theorem protected_expr_record_fields c d m mf t i:c<>d->ConstructorFrame c m mf->
 exprRecordFields d mf t i=exprRecordFields d m t i.
Proof.
 intros Different Frame;destruct d;cbn[exprRecordFields];try reflexivity;
 unfold packedFieldLow,packedFieldHigh;
 repeat rewrite(protected_constructor_field c _ m mf t i _ Different Frame);
 try reflexivity.
 now rewrite(protected_expr_literal c m mf t i Different Frame).
Qed.
Theorem protected_expr_rows A rows c d make m mf t:c<>d->U t<2->ConstructorFrame c m mf->
 ExprRowsObserved A rows d make m t->ExprRowsObserved A rows d make mf t.
Proof.
 intros Different Tier Frame[Count Fields];split.
 - now rewrite(protected_constructor_count c d m mf t Different Tier Frame).
 - intros i key Row;rewrite(protected_expr_record_fields c d m mf t i Different Frame);apply Fields;exact Row.
Qed.
End AguaLArenaExprProtected.
Print Assumptions AguaLArenaExprProtected.protected_expr_record_fields.
