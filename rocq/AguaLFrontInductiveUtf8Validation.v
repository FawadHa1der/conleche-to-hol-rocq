(** The complete source validator gives exactly the same result in the
    concrete byte representation and the rich UTF-8 interpretation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC AguaLFrontUtf8State
 AguaLFrontInductiveUtf8Lookup AguaLFrontInductiveUtf8Order AguaLFrontInductiveUtf8Recursors.
Import ListNotations ScanTypes AguaLFrontUtf8State AguaLFrontInductiveUtf8Lookup
 AguaLFrontInductiveUtf8Order AguaLFrontInductiveUtf8Recursors.
Unset Implicit Arguments.
Module AguaLFrontInductiveUtf8Validation.
Theorem validation_shapes left right:
 (forall i,ExportC.name left i=ExportC.name right i)->
 (forall i,ResultShape ExprShape(ExportC.expr left i)(ExportC.expr right i))->forall tys cts rcs,
 ExportC.validateInd left tys cts rcs=ExportC.validateInd right tys cts rcs.
Proof.
 intros Names Exprs tys cts rcs;unfold ExportC.validateInd.
 destruct(existsb typeIsUnsafe tys);[reflexivity|].
 destruct(negb(forallb(Nat.eqb(hd 0(map typeNumParams tys)))(map typeNumParams tys)));[reflexivity|].
 rewrite(mapM_equal _ _ (fun t=>Names(cvName(typeCV t))) tys).
 destruct(ExportC.mapM(fun t=>ExportC.name right(cvName(typeCV t)))tys)as[err|tyNames];cbn[ExportC.bind];[reflexivity|].
 pose proof(mapM_shapes _ _ ExprShape(fun t=>Exprs(cvType(typeCV t)))tys)as Types.
 destruct(ExportC.mapM(fun t=>ExportC.expr left(cvType(typeCV t)))tys)as[e|raw],
   (ExportC.mapM(fun t=>ExportC.expr right(cvType(typeCV t)))tys)as[f|rich];
 cbn[ResultShape]in Types;try contradiction;cbn[ExportC.bind];[now subst f|].
 assert(Listed:ExportC.mapM(fun t=>ExportC.mapM(ExportC.name left)(typeCtors t))tys=
   ExportC.mapM(fun t=>ExportC.mapM(ExportC.name right)(typeCtors t))tys).
 { apply mapM_equal;intro t;apply mapM_equal;exact Names. }
 rewrite Listed;destruct(ExportC.mapM(fun t=>ExportC.mapM(ExportC.name right)(typeCtors t))tys)as[err|listed];cbn[ExportC.bind];[reflexivity|].
 rewrite(mapM_equal _ _ (fun c=>Names(cvName(ctorCV c))) cts).
 destruct(ExportC.mapM(fun c=>ExportC.name right(cvName(ctorCV c)))cts)as[err|ctorNames];cbn[ExportC.bind];[reflexivity|].
 destruct(negb(Name_nodup(List.concat listed)));[reflexivity|].
 destruct(negb(Nat.eqb(List.length(List.concat listed))(List.length cts)));[reflexivity|].
 rewrite(order_shapes left right Names Exprs).
 destruct(ExportC.orderCtors right(hd 0(map typeNumParams tys))ctorNames cts tyNames listed)as[err|ordered];cbn[ExportC.bind];[reflexivity|].
 rewrite(expected_k_shapes raw rich Types).
 assert(Recs:forall rs,ExportC.mapM(ExportC.validateRec left(hd 0(map typeNumParams tys))(List.length tys)(List.length ordered)
   (ExportC.kExpected rich listed ordered)tyNames raw)rs=
   ExportC.mapM(ExportC.validateRec right(hd 0(map typeNumParams tys))(List.length tys)(List.length ordered)
   (ExportC.kExpected rich listed ordered)tyNames rich)rs).
 { apply mapM_equal;intro record;apply recursor_shapes;assumption. }
 rewrite Recs;reflexivity.
Qed.
Theorem utf8_validation raw rich:Utf8State raw rich->forall tys cts rcs,
 ExportC.validateInd(ExportC.stateLk raw)tys cts rcs=ExportC.validateInd(ExportC.stateLk rich)tys cts rcs.
Proof. intro Related;destruct(state_lookup_shapes raw rich Related)as[Names Exprs];apply validation_shapes;assumption. Qed.
End AguaLFrontInductiveUtf8Validation.
Print Assumptions AguaLFrontInductiveUtf8Validation.utf8_validation.
