(** Data statements never invoke recursive source execution. Their source
    behavior is independent of the interpreter fuel/callee continuation,
    which makes loop backedge fuel accounting exact for such bodies. *)
From ConLeche Require Import AguaL AguaLDataStatements.
Import AguaLDataStatements.
Set Implicit Arguments.
Module AguaLDataSourceFuel.
Theorem data_step_continuation s : DataStatement s -> forall p q run run' l,
  AguaL.step p run s l=AguaL.step q run' s l.
Proof.
  intro Data; induction Data; intros p q run run' l; cbn [AguaL.step]; try reflexivity.
  - rewrite (IHData1 p q run run' l).
    destruct (AguaL.step q run' a l) as [[signal mid]|err]; cbn [AguaL.bind]; [destruct signal|]; try reflexivity.
    apply IHData2.
  - destruct (AguaL.evalC condition l) as [[]|err]; cbn [AguaL.bind]; [apply IHData1|apply IHData2|reflexivity].
Qed.
Theorem data_step_fuel s : DataStatement s -> forall p n m l,
  AguaL.step p (AguaL.exec p n) s l=AguaL.step p (AguaL.exec p m) s l.
Proof. intros Data p n m l; apply data_step_continuation,Data. Qed.
Theorem data_exec_positive_fuel s : DataStatement s -> forall p n m l,
  AguaL.exec p (Datatypes.S n) s l=AguaL.exec p (Datatypes.S m) s l.
Proof. intros Data p n m l; apply data_step_fuel,Data. Qed.
Print Assumptions data_step_continuation.
End AguaLDataSourceFuel.
